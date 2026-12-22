"""Small exact polynomial-identity and nonnegative-cone kernel. No symbolic-algebra dependency."""
import ast
from collections import defaultdict
from fractions import Fraction

def need(ok,reason):
    if not ok:raise ValueError(reason)

class Poly:
    def __init__(self,terms):
        self.terms={key:Fraction(val) for key,val in terms.items() if val}

    @classmethod
    def constant(cls,value):
        return cls({():value})

    @classmethod
    def variable(cls,name):
        return cls({(name,):1})

    def __add__(self,other):
        d=defaultdict(Fraction,self.terms)
        for mon,x in other.terms.items():d[mon]+=x
        return Poly(d)

    def __neg__(self):
        return Poly({mon:-x for mon,x in self.terms.items()})

    def __sub__(self,other):
        return self+(-other)

    def __mul__(self,other):
        d=defaultdict(Fraction)
        for a,x in self.terms.items():
            for b,y in other.terms.items():d[tuple(sorted(a+b))]+=x*y
        return Poly(d)

    def power(self,e):
        need(0<=e<=20,"invalid exponent")
        out=Poly.constant(1)
        for _ in range(e):out=out*self
        return out

    def __eq__(self,other):
        return isinstance(other,Poly) and self.terms==other.terms

def parse(text,env,nonnegative=False,terms=None,identities=None):
    """Proof mode permits only positive operations, square(raw), zero(eq,raw)."""
    need(type(text) is str and len(text)<=3000,"bad expression")
    def go(node,cone):
        if isinstance(node,ast.Constant) and type(node.value) is int:
            need(node.value>=0,"negative literal")
            return Poly.constant(node.value)
        if isinstance(node,ast.Name):
            symbols=terms if cone else env
            need(node.id in symbols,"unknown or unavailable fact "+node.id)
            return symbols[node.id]
        if isinstance(node,ast.UnaryOp) and isinstance(node.op,ast.USub) and not cone:
            return -go(node.operand,False)
        if isinstance(node,ast.BinOp):
            x=go(node.left,cone)
            if isinstance(node.op,(ast.Div,ast.Pow)):
                need(isinstance(node.right,ast.Constant) and type(node.right.value) is int,"bad denominator or power")
                y=node.right.value
                if isinstance(node.op,ast.Pow):return x.power(y)
                need(y>0,"nonpositive denominator")
                return x*Poly.constant(Fraction(1,y))
            y=go(node.right,cone)
            if isinstance(node.op,ast.Add):return x+y
            if isinstance(node.op,ast.Mult):return x*y
            if isinstance(node.op,ast.Sub) and not cone:return x-y
        if cone and isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and not node.keywords:
            if node.func.id=="square" and len(node.args)==1:
                return go(node.args[0],False).power(2)
            if node.func.id=="zero" and len(node.args)==2 and isinstance(node.args[0],ast.Name):
                name=node.args[0].id
                need(name in identities,"unavailable equality")
                return identities[name]*go(node.args[1],False)
        raise ValueError("operation outside proof cone")
    return go(ast.parse(text,mode="eval").body,nonnegative)

class Kernel:
    def __init__(self,variables,certificate):
        self.env={v:Poly.variable(v) for v in variables.split()}
        self.cert=certificate
        self.used=set()
        self.facts={}
        self.zeros={}

    def raw(self,text):
        return parse(text,self.env)

    def define(self,name,expression):
        need(name not in self.env,"shadowed symbol")
        self.env[name]=self.raw(expression)

    def input(self,name,expression):
        need(name not in self.facts,"duplicate input")
        self.facts[name]=self.raw(expression)

    def equality(self,name,expression):
        need(name not in self.zeros,"duplicate equality")
        self.zeros[name]=self.raw(expression)

    def step(self,name,goal,case=None):
        need(name not in self.used and name not in self.facts,"reused step")
        need(name in self.cert,"missing proof step "+name)
        known=dict(self.facts)
        if case is not None:known["branch"]=self.raw(case)
        value=parse(self.cert[name],self.env,True,known,self.zeros)
        target=self.raw(goal)
        need(value==target,"wrong polynomial for "+name)
        self.used.add(name)
        if case is None:self.facts[name]=target

    def absurd(self,name,hypothesis):
        self.step(name,"-1",hypothesis)

    def identity(self,name,expression,modulo=None):
        self.step(name,expression)
        ref=self.raw("0") if modulo is None else self.zeros[modulo]
        need(self.facts[name]==ref,"not an equality: "+name)

    def finish(self):
        need(set(self.cert)==self.used,"unconsumed proof steps")
        return len(self.used)
