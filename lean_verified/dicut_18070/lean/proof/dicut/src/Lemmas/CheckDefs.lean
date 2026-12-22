/-!
# The numeric checker (Mathlib-free, evaluated by the kernel)

Bool functions only; their soundness is proved in `Lemmas.CheckSound`.
-/

namespace TournamentPartition.Check

/-- Newton iteration for the integer square root (untrusted: only `B * B > k` is used). -/
def newton : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f + 1, n, x => if x = 0 then 0 else
      let y := (x + n / x) / 2
      if y < x then newton f n y else x

def isqrt (n : Nat) : Nat := newton 64 n n

/-- Least cost at a fixed `s` (same definition as `sterm`). -/
def stermC (k s : Nat) : Nat :=
  s * s + (k - s) / (2 * s + 1) + min ((k - s) % (2 * s + 1)) (2 * s + 2 - (k - s) % (2 * s + 1))

/-- Same definition as `Ecb`. -/
def EcbC (k B : Nat) : Nat := ((List.range B).map (stermC k)).foldr min k

/-- (U) and (V) at `l = ln / ld`, denominators cleared. -/
def uvB (k D s b ln ld : Int) : Bool :=
  decide (2 * k * (D + s * s + s) * ld - 2 * k * ln <
      2 * k * ld * (2 * s * (s + 1)) + (k - 2 * s - 2 * b) * (2 * (s + 1) * ln + (k - (D + s * s + s)) * ld)) &&
  (decide (s = 0) || decide (2 * (k - 2 * s) * ((D + s * s + s) * ld - ln) <
      (k - 2 * b) * ((k - (D + s * s + s)) * ld + 2 * s * (k * ld - ln))
        - 2 * (k - 2 * s) * ld * (k - 2 * s - 2 * b) * (s - 1)))

/-- The bound `l* = min(D, l*(s))` as a fraction. -/
def lnum (k D s : Int) : Int :=
  if s = 0 then D else
  if D * (k - 2 * s * s - 2 * s) ≤ k * (k - 2 * s * s - 2 * s) - (k - s) * (k - (D + s * s + s)) then D
  else k * (k - 2 * s * s - 2 * s) - (k - s) * (k - (D + s * s + s))

def lden (k D s : Int) : Int :=
  if s = 0 then 1 else
  if D * (k - 2 * s * s - 2 * s) ≤ k * (k - 2 * s * s - 2 * s) - (k - s) * (k - (D + s * s + s)) then 1
  else k - 2 * s * s - 2 * s

def bmaxC (k D s : Int) : Int :=
  min (2 * D - 2 * s) ((2 * lnum k D s - 2 * s * lden k D s) / lden k D s)

def uvAll (k D s : Int) : Bool :=
  decide (lnum k D s < s * lden k D s) ||
  (uvB k D s 0 s 1 && uvB k D s 0 (lnum k D s) (lden k D s) &&
    uvB k D s (bmaxC k D s) s 1 && uvB k D s (bmaxC k D s) (lnum k D s) (lden k D s)) ||
  (List.range ((bmaxC k D s).toNat + 1)).all fun b =>
    uvB k D s b (2 * s + b) 2 && uvB k D s b (lnum k D s) (lden k D s)

def sOK (k D s : Int) : Bool :=
  decide (D + (D + s * s + s) < k) && decide ((s + 1) * k < (k - s) * (k - (D + s * s + s))) &&
  decide (0 < k - 2 * s * s - 2 * s) && uvAll k D s

def hOK (k D h : Int) : Bool :=
  decide (2 * D + h * h + h < k) && decide (4 * D + h ≤ k) &&
  decide ((D + 1) * k < (k - D) * (k - (D + h * h + h)))

def smaxC (k D : Int) (h : Nat) : Int :=
  if 1 ≤ h && hOK k D h then min D ((D + (h : Int) * h) / (2 * (h : Int))) else D

/-- Untrusted choice of `h` (any value is sound). -/
def bestH (k D : Int) (n : Nat) : Nat :=
  (List.range n).foldl (fun best h => if decide (smaxC k D h < smaxC k D best) then h else best) 0

def checkD (k : Int) (D : Int) (h : Nat) : Bool :=
  decide (0 ≤ D) && decide (2 * D + 1 ≤ k) && decide (4 * D ≤ k) &&
  (List.range ((smaxC k D h).toNat + 1)).all fun s => sOK k D s

def checkK (k : Nat) : Bool :=
  decide (k < (isqrt k + 2) * (isqrt k + 2)) &&
  checkD k ((EcbC k (isqrt k + 2) : Int) - 2)
    (bestH k ((EcbC k (isqrt k + 2) : Int) - 2) (isqrt k + 2))

def checkRange (lo len : Nat) : Bool := (List.range len).all fun i => checkK (lo + i)

end TournamentPartition.Check
