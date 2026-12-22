import Lemmas.CheckDefs
/-!
# The box-tree checker for the summary exhaustion (Mathlib-free, evaluated by the kernel)

Soundness is proved in `Lemmas.TreeSound`.  (AI checks only.)
-/

namespace TournamentPartition.Check

/-- Same definition as `least`. -/
def leastC (size total take : Int) : Int :=
  if size = 0 then 0 else
    total / size * take + max 0 (take - size + (total - total / size * size))

/-- Conditions (B1), (B2) of Lemma B at level `h`. -/
def lvlOK (k D s b h : Nat) : Bool :=
  decide ((D : Int) + ((D : Int) + h * h + h) < k) &&
  (decide (b ≠ 0) || decide (((s : Int) + 1) * k < ((k : Int) - s) * ((k : Int) - ((D : Int) + h * h + h))))

/-- Largest level `≤ 8` up to which Lemma B applies (`0` if none). -/
def Hmax (k D a b : Nat) : Nat :=
  if b ≠ 0 && k < (a - b - 1) / 2 + 2 * b then 0 else
  ((List.range 8).foldl (fun (acc : Nat × Bool) h =>
    if acc.2 && lvlOK k D ((a - b - 1) / 2) b (h + 1) then (h + 1, true) else (acc.1, false)) (0, true)).1

/-- A leaf: code `(h * 2 + side) * 64 + q`. -/
def leafOK (k D a b H : Nat) (L1 L2 H1 H2 : Int) (code : Nat) : Bool :=
  decide (code / 64 / 2 ≤ H) && decide (code % 64 ≤ b) && decide ((a - b - 1) / 2 + code % 64 ≤ a) &&
  decide (0 ≤ (if code / 64 % 2 = 0 then (k : Int) - (code / 64 / 2 : Nat) else (k : Int) + 1 + (code / 64 / 2 : Nat))
      - ((a - b - 1) / 2 : Nat) - 2 * (code % 64 : Nat)) &&
  decide ((if code / 64 % 2 = 0 then (k : Int) - (code / 64 / 2 : Nat) else (k : Int) + 1 + (code / 64 / 2 : Nat))
      - ((a - b - 1) / 2 : Nat) - 2 * (code % 64 : Nat) ≤ (2 * k + 1 : Int) - a - b) &&
  decide (2 * (-(((a - b - 1) / 2 : Nat) : Int) * k
      + leastC a L2 ((((a - b - 1) / 2 : Nat) : Int) + (code % 64 : Nat))
      + leastC b H2 ((b : Int) - (code % 64 : Nat)) - H1
      + leastC ((2 * k + 1 : Int) - a - b) (((a : Int) - b) * k - L1 + H2)
          ((if code / 64 % 2 = 0 then (k : Int) - (code / 64 / 2 : Nat) else (k : Int) + 1 + (code / 64 / 2 : Nat))
            - ((a - b - 1) / 2 : Nat) - 2 * (code % 64 : Nat)))
    < (k : Int) - ((D : Int) + (code / 64 / 2 : Nat) * (code / 64 / 2 : Nat) + (code / 64 / 2 : Nat)))

/-- Preorder walk of a box tree: `0` = split the longer side at the midpoint, `c + 1` = leaf `c`. -/
def go (k D a b H : Nat) : Nat → List Nat → Int → Int → Int → Int → Option (List Nat)
  | 0, _, _, _, _, _ => none
  | _ + 1, [], _, _, _, _ => none
  | f + 1, c :: rest, L1, L2, H1, H2 =>
    if c = 0 then
      if H2 - H1 ≤ L2 - L1 then
        match go k D a b H f rest L1 ((L1 + L2) / 2) H1 H2 with
        | some r => go k D a b H f r ((L1 + L2) / 2 + 1) L2 H1 H2
        | none => none
      else
        match go k D a b H f rest L1 L2 H1 ((H1 + H2) / 2) with
        | some r => go k D a b H f r L1 L2 ((H1 + H2) / 2 + 1) H2
        | none => none
    else if leafOK k D a b H L1 L2 H1 H2 (c - 1) then some rest else none

def checkTree (k D a b : Nat) (t : List Nat) : Bool :=
  match go k D a b (Hmax k D a b) (t.length + 1) t ((a * (a - 1) / 2 : Nat) : Int) ((a * D : Nat) : Int)
      ((b * (b - 1) / 2 : Nat) : Int) ((b * D : Nat) : Int) with
  | some [] => true
  | _ => false

/-- All block shapes `(a, b)`: `1 ≤ a ≤ 2D + 1`, `b < a`, `a - b` odd. -/
def allPairs (D : Nat) : List (Nat × Nat) :=
  (List.range (2 * D + 1)).flatMap fun i =>
    (List.range (i + 1)).filterMap fun b => if (i + 1 - b) % 2 = 1 then some (i + 1, b) else none

def allOK (k D : Nat) : List (Nat × Nat) → List (List Nat) → Bool
  | [], [] => true
  | p :: ps, t :: ts => checkTree k D p.1 p.2 t && allOK k D ps ts
  | _, _ => false

theorem allOK_nil (k D : Nat) : allOK k D [] [] = true := rfl

theorem allOK_cons (k D a b : Nat) (t : List Nat) (ps : List (Nat × Nat)) (ts : List (List Nat))
    (h1 : checkTree k D a b t = true) (h2 : allOK k D ps ts = true) :
    allOK k D ((a, b) :: ps) (t :: ts) = true := by
  simp only [allOK, h1, h2, Bool.and_self]

end TournamentPartition.Check
