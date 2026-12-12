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

-- Study SHA-256: 9fea68711169e2b0e950d621be6a0268dba4f2fc8a448cf44ad3763cf450e591
-- Report SHA-256 (canonical JSON): bc4fbccf526ef1fb5717d60b34d7756033b40421ea2f41e61f699855b1a35282
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- proxy-error
def claim0 : Verdict := exceeds (9632488470000000000) (6034581690000000000)
theorem claim0_result : claim0 = supported := by
  decide +kernel
#print axioms claim0_result

-- proxy-plates
def claim1 : Verdict := exceeds (600) (300)
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- proxy-both
def claim2 : Verdict := every [claim0, claim1]
theorem claim2_result : claim2 = supported := by
  simp only [claim2, claim0_result, claim1_result]
  decide
#print axioms claim2_result

-- volume-error
def claim3 : Verdict := exceeds (949851930000000000) (603458169000000000)
theorem claim3_result : claim3 = supported := by
  decide +kernel
#print axioms claim3_result

-- volume-plates
def claim4 : Verdict := exceeds (600) (300)
theorem claim4_result : claim4 = supported := by
  decide +kernel
#print axioms claim4_result

-- volume-both
def claim5 : Verdict := every [claim3, claim4]
theorem claim5_result : claim5 = supported := by
  simp only [claim5, claim3_result, claim4_result]
  decide
#print axioms claim5_result
