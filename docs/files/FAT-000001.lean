import Std

/- Fat v1. The formal boundary begins at selected, scaled observations.
   All inequalities are exact. No probability model is asserted by the kernel. -/
namespace Fat

inductive Verdict where
  | supported
  | contradicted
  | inconclusive
  deriving DecidableEq, Repr

open Verdict

def hits (xs : List Nat) (cut : Nat) : Nat :=
  (xs.filter fun x => decide (cut ≤ x)).length

-- The score test at z = 2, with p expressed as an integer percentage.
def classify (k n p minimum : Nat) : Verdict :=
  if n < minimum then inconclusive
  else if 4*n*p*(100-p) < (100*k - n*p)^2 then supported
  else if 4*n*p*(100-p) < (n*p - 100*k)^2 then contradicted
  else inconclusive

def check (xs : List Nat) (cut p minimum : Nat) : Verdict :=
  classify (hits xs cut) xs.length p minimum

def both : Verdict → Verdict → Verdict
  | contradicted, _ | _, contradicted => contradicted
  | supported, supported => supported
  | _, _ => inconclusive

def every (xs : List Verdict) : Verdict := xs.foldr both supported

-- Reported numerical quantities enter as fractions with positive denominators.
def exceeds (a b : Int) : Verdict :=
  if a > b then supported else contradicted

def positiveInterval (lo hi : Int) : Verdict :=
  if lo > 0 then supported else if hi < 0 then contradicted else inconclusive

def survival (z : Int) (p denom : Nat) : Verdict :=
  if denom = 0 ∨ p * 20 ≥ denom ∨ z = 0 then inconclusive
  else if z > 0 then supported else contradicted

theorem survival_support (z : Int) (p denom : Nat)
    (h : survival z p denom = supported) : z > 0 ∧ p * 20 < denom := by
  unfold survival at h
  split at h
  · contradiction
  next h' =>
    split at h
    · omega
    · contradiction

theorem support_direction (k n p minimum : Nat)
    (h : classify k n p minimum = supported) :
    minimum ≤ n ∧ n*p < 100*k := by
  unfold classify at h
  split at h
  · contradiction
  next hn =>
    refine ⟨Nat.le_of_not_gt hn, ?_⟩
    by_cases le : 100*k ≤ n*p
    · simp [Nat.sub_eq_zero_of_le le] at h
      split at h <;> contradiction
    · exact Nat.lt_of_not_ge le

theorem every_supported (xs : List Verdict) :
    every xs = supported ↔ ∀ v ∈ xs, v = supported := by
  have pair (a b : Verdict) : both a b = supported ↔ a = supported ∧ b = supported := by
    cases a <;> cases b <;> simp [both]
  induction xs with
  | nil => simp [every]
  | cons a xs ih =>
    change both a (every xs) = supported ↔ _
    simp [pair, ih]

end Fat

-- Study SHA-256: 25eaa3a5742acf3d410dffde44d19ef240b7a3978b9d5b6663a2a7d04d605268
-- Report SHA-256 (canonical JSON): 93d2eeb0250a89c76ebf0b231707d9b07a42d46442a7733b5ecbfd3639743376
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- rp-smaller
def claim0 : Verdict := exceeds (9400) (8730)
theorem claim0_result : claim0 = supported := by
  decide +kernel
#print axioms claim0_result

-- rp-majority
def claim1 : Verdict := exceeds (4200) (4850)
theorem claim1_result : claim1 = contradicted := by
  decide +kernel
#print axioms claim1_result

-- rp-score
def claim2 : Verdict := exceeds (2104604131255137500000000000000) (1893010735723160625000000000000)
theorem claim2_result : claim2 = supported := by
  decide +kernel
#print axioms claim2_result

-- rp-vs-p
def claim3 : Verdict := exceeds (15678904610964462500000000000000) (15144085885785285000000000000000)
theorem claim3_result : claim3 = supported := by
  decide +kernel
#print axioms claim3_result

-- rp-unadjusted-vs-p
def claim4 : Verdict := exceeds (12673342324721085000000000000000) (12755223505141410000000000000000)
theorem claim4_result : claim4 = contradicted := by
  decide +kernel
#print axioms claim4_result

-- rp-gain
def claim5 : Verdict := positiveInterval (-20188171176238133) (945442516086623)
theorem claim5_result : claim5 = inconclusive := by
  decide +kernel
#print axioms claim5_result

-- rp-consistent
def claim6 : Verdict := every [claim3, claim4]
theorem claim6_result : claim6 = contradicted := by
  simp only [claim6, claim3_result, claim4_result]
  decide
#print axioms claim6_result
