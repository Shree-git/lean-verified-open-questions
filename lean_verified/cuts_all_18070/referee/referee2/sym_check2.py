#!/usr/bin/env python3
"""Independent SymPy replay of cone.json against goals restated here from NOTE.md (not
imported from check.py).  Each certificate must (i) use only cone operations on previously
established nonnegative facts, and (ii) equal its goal polynomial exactly."""
import ast, json, sys
import sympy as sp

def cone_eval(text, facts, env, zeros):
    def raw(node):
        return sp.sympify(ast.unparse(node), locals=env)
    def go(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and node.value >= 0:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name):
            if node.id not in facts: raise ValueError("unknown fact " + node.id)
            return facts[node.id]
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Div):
                assert isinstance(node.right, ast.Constant) and node.right.value > 0
                return go(node.left) / node.right.value
            if isinstance(node.op, ast.Pow):
                assert isinstance(node.right, ast.Constant) and node.right.value >= 0
                return go(node.left) ** node.right.value
            if isinstance(node.op, ast.Add): return go(node.left) + go(node.right)
            if isinstance(node.op, ast.Mult): return go(node.left) * go(node.right)
        if isinstance(node, ast.Call) and node.func.id == "square": return raw(node.args[0]) ** 2
        if isinstance(node, ast.Call) and node.func.id == "zero": return zeros[node.args[0].id] * raw(node.args[1])
        raise ValueError("non-cone operation: " + ast.unparse(node))
    return sp.expand(go(ast.parse(text, mode="eval").body))

class K:
    def __init__(self, vs, cert):
        self.env = {v: sp.Symbol(v) for v in vs.split()}; self.cert = dict(cert); self.facts = {}; self.n = 0
    def d(self, name, e): self.env[name] = sp.sympify(e, locals=self.env)
    def h(self, name, e): self.facts[name] = sp.sympify(e, locals=self.env)
    def q(self, name, goal, branch=None, identity=False):
        f = dict(self.facts)
        if branch is not None: f["branch"] = sp.sympify(branch, locals=self.env)
        val = cone_eval(self.cert.pop(name), f, self.env, {})
        g = sp.expand(sp.sympify(goal, locals=self.env))
        if sp.expand(val - g) != 0: raise ValueError(f"step {name}: certificate != goal")
        if identity and g != 0: raise ValueError(f"identity {name} not zero")
        if branch is None: self.facts[name] = g
        self.n += 1
    def done(self):
        if self.cert: raise ValueError("unused " + str(list(self.cert)))
        return self.n

def construction(sig, cert):
    k_ = K("s t e i j", cert)
    k_.d("a", "2*s+1"); k_.d("b", "2*t+1"); k_.d("sig", str(sig)); k_.d("lam", "a*t+sig*e")
    k_.d("n", "a*b+2*sig*e"); k_.d("k", "(n-1)/2"); k_.d("U", "s+t+1+e"); k_.d("M", "s*t" if sig == 1 else "s*t-e")
    k_.d("S", "(s+t-k)*i+s*(k-i)+sig*j")
    for v in "stej": k_.h(v + "n", v)
    k_.h("ej", "e-j"); k_.h("bound", "k+1-U")       # 0<=j<=e, and C<=k+1 from the pair (1,n)
    k_.q("cross", "a*t-(lam-sig*e)", identity=True); k_.q("order", "n-a-2*lam", identity=True)
    k_.q("size", "k-s-lam", identity=True); k_.q("room", "lam-e"); k_.q("slope", "k-t")
    k_.q("sum", "S-((t-k)*i+s*k+sig*j)", identity=True)
    k_.h("gaplo", "s-i"); k_.q("low", "S-M"); del k_.facts["gaplo"], k_.facts["low"]
    k_.h("gaphi", "i-s-1"); k_.q("high", "-M-S"); del k_.facts["gaphi"], k_.facts["high"]
    k_.q("cost", "k-2*M-(U-1)", identity=True); k_.q("transfer", "k*(k+1)/2-M-(k**2+U-1)/2", identity=True)
    return k_.done()

def inverse(cert):
    k_ = K("s k D l b j U V d", cert)
    for nm, e in [("n", "2*k+1"), ("a", "b+2*s+1"), ("m", "n-a-b"), ("p", "k-s"), ("y", "m-p"), ("mu", "(k-D)/2"),
                  ("delta", "D-l"), ("spread", "p*(V-U)")]: k_.d(nm, e)
    # hypotheses from NOTE: s,b>=0 (3); l>=(a-1)/2 internal arcs (134); l<=D (93);
    # k>=4D+1, k>=2D+1, (2); sign bounds averaged (144); U<=V (142)
    for nm, e in [("sn", "s"), ("bn", "b"), ("ls", "l-(a-1)/2"), ("dn", "delta"), ("large", "k-4*D-1"),
                  ("gap", "k-2*D-1"), ("size", "5*k-2*D-(D+1)**2"), ("least", "s*(l-k)+p*U-mu"),
                  ("most", "(s+1)*(k-l)-p*V-mu"), ("ord", "V-U")]: k_.h(nm, e)
    k_.q("lower", "l-s"); k_.q("room", "y-4*delta-1"); k_.q("positive", "p-1"); k_.q("spreadcap", "delta-spread")
    k_.q("bottom", "4*p*(U-s)+3*p"); k_.q("top", "4*p*(s-V)+3*p")
    k_.h("left", "4*(U-s)+3"); k_.h("right", "4*(s-V)+3")     # divide by p>0
    k_.q("Y", "y")
    # integrality branches (NOTE:162): U>s gives spread >= y(s+1-U); V<s gives spread >= y(V-s+1)
    k_.q("tooHigh", "-1", branch="4*spread-4*y*(s+1-U)"); k_.q("tooLow", "-1", branch="4*spread-4*y*(V-s+1)")
    k_.h("us", "s-U"); k_.h("vs", "V-s")
    k_.h("lo", "s*(j-k)+p*U-mu"); k_.h("hi", "(s+1)*(k-j)-p*V-mu")   # the two final sets (NOTE:166-167)
    k_.d("t", "j-s"); k_.d("eta", "(n-(2*s+1)*(2*t+1))/2")
    k_.q("product", "eta-k+j+2*s*t", identity=True)
    k_.q("posBound", "s*t-mu"); k_.q("negBound", "k-j-s*t-mu")
    k_.q("dplus", "D-j+eta"); k_.q("dminus", "D-j-eta")
    k_.q("exact", "k*(k+1)/2-(k-d)/2-(k**2+d)/2", identity=True)
    k_.q("overlap", "(k**2+d)/2-(n**2/8-n/4+(d+1)/2-3/8)", identity=True)
    return k_.done()

def ranges(cert):
    k_ = K("w D", cert); k_.d("k", "(w**2-1)/2")
    k_.h("u", "w-11"); k_.h("cap", "13*w/10-D"); k_.h("dn", "D")
    k_.q("trial", "(3*w/10+3/2)**2-(2*w+1)"); k_.q("large", "k-4*D-1"); k_.q("size", "5*k-2*D-(D+1)**2")
    return k_.done()

def connector(cert):
    k_ = K("D l h z q s k b i", cert); k_.d("change", "l-h-z")
    k_.h("ln", "l"); k_.h("hn", "h"); k_.h("left", "z-l+D"); k_.h("right", "D-h-z")
    k_.q("upper", "D-change"); k_.q("lower", "D+change")
    k_.q("move", "(s+q+1)+(k+1-s-2*q-2)+(q+1)-(k+1)", identity=True)
    k_.q("opposite", "(b+2*s+1-(s+q))-(b-q)-(s+1)", identity=True)
    k_.q("odd", "2*k+1-(b+2*s+1)-b-2*(k-s-b)", identity=True)
    k_.q("even", "2*k+1-(b+2*s)-b-(2*(k-s-b)+1)", identity=True)
    return k_.done()

c = json.load(open(sys.argv[1]))
print("below", construction(1, c["below"]), "above", construction(-1, c["above"]),
      "ranges", ranges(c["ranges"]), "connector", connector(c["connector"]), "inverse", inverse(c["inverse"]))
print("SYM CHECK OK")
