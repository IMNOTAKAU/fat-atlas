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

-- Study SHA-256: 368f87a658ebc5bbd903589e352ea24be5091d48debeb727d4e662eb3e89936d
-- Report SHA-256 (canonical JSON): 88396ede3fc66d399aec7564e5cb4b9451535674c325e075aeaf9e2c74eec5bc
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- family-beats-state
def claim0 : Verdict := positiveInterval (-4303345685444987) (4686878675708283)
theorem claim0_result : claim0 = inconclusive := by
  decide +kernel
#print axioms claim0_result

-- state-beats-chance
def claim1 : Verdict := positiveInterval (1690352908343581) (7707758326355203)
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- family-beats-chance
def claim2 : Verdict := positiveInterval (139605357270587) (1017246831906197)
theorem claim2_result : claim2 = supported := by
  decide +kernel
#print axioms claim2_result

-- state-beats-gate
def claim3 : Verdict := positiveInterval (2573939226641313) (3356329609361071)
theorem claim3_result : claim3 = supported := by
  decide +kernel
#print axioms claim3_result

-- both-informative
def claim4 : Verdict := every [claim1, claim2]
theorem claim4_result : claim4 = supported := by
  simp only [claim4, claim1_result, claim2_result]
  decide
#print axioms claim4_result
