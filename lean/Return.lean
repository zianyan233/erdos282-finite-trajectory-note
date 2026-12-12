import Lifting
import Mathlib.Tactic.LinearCombination

namespace OddLift

def Q (u : ℕ) := 3*u^2 + 3*u + 1
def Y (u : ℕ) := 86*u+17
def T (u : ℕ) := u + Y u ^ 2 * (Q u / 559)
def Digit (r : ℕ) : Prop := r=59 ∨ r=241 ∨ r=317 ∨ r=499
def S (u v : ℕ) := 559 + Y v ^ 2 * (3*u+3*v+3) + 86*(Y u+Y v)*Q u

theorem digit_props {r : ℕ} (h : Digit r) :
    r < 559 ∧ 559 ∣ Q r ∧ Nat.Coprime 559 (S r r) := by
  rcases h with rfl|rfl|rfl|rfl <;> decide

theorem qmod {u v : ℕ} (h : u ≡ v [MOD 559]) : Q u ≡ Q v [MOD 559] :=
  (((h.pow 2).mul_left 3).add (h.mul_left 3)).add_right 1

theorem qroot {r u : ℕ} (h : Digit r) (hu : u ≡ r [MOD 559]) : 559 ∣ Q u :=
  Nat.modEq_zero_iff_dvd.mp ((qmod hu).trans (Nat.modEq_zero_iff_dvd.mpr (digit_props h).2.1))

theorem smod {u v r : ℕ} (hu : u ≡ r [MOD 559]) (hv : v ≡ r [MOD 559]) :
    S u v ≡ S r r [MOD 559] := by
  have yu : Y u ≡ Y r [MOD 559] := (hu.mul_left 86).add_right 17
  have yv : Y v ≡ Y r [MOD 559] := (hv.mul_left 86).add_right 17
  exact (((yv.pow 2).mul (((hu.mul_left 3).add (hv.mul_left 3)).add_right 3)).add_left 559).add
    (((yu.add yv).mul_left 86).mul (qmod hu))

theorem shifted {u : ℕ} (h : 559 ∣ Q u) : 559 * T u = 559*u + Y u^2 * Q u := by
  unfold T
  rw [Nat.mul_add, Nat.mul_left_comm 559 (Y u ^ 2), Nat.mul_div_cancel' h]

theorem secant {r : ℕ} (h : Digit r) : Branch 559 T r := by
  refine ⟨(digit_props h).1, fun x y => ?_⟩
  let u := r+559*x
  let v := r+559*y
  have hu : u ≡ r [MOD 559] := by simp [u,Nat.ModEq]
  have hv : v ≡ r [MOD 559] := by simp [v,Nat.ModEq]
  refine ⟨S u v, ?_, ?_⟩
  · rw [Nat.coprime_comm]
    change Nat.gcd (S u v) 559 = 1
    rw [(smod hu hv).gcd_eq]
    exact (digit_props h).2.2.symm.gcd_eq_one
  · change T u + y*S u v = T v + x*S u v
    apply Nat.mul_left_cancel (show 0 < 559 by decide)
    rw [Nat.mul_add 559 (T u), Nat.mul_add 559 (T v), shifted (qroot h hu),
      shifted (qroot h hv)]
    unfold S Y Q u v
    ring

theorem realizes (rs : List ℕ) (h : ∀ r ∈ rs, Digit r) :
    ∃ j : ℕ, j < 559 ^ rs.length ∧
      ∀ u, Reads 559 T rs u ↔ u ≡ j [MOD 559 ^ rs.length] :=
  cylinder (by decide) rs (fun r hr => secant (h r hr))

theorem rise {u : ℕ} (h : 559 ∣ Q u) : u < T u := by
  have hp : 0 < Q u := by unfold Q; omega
  have hp' : 0 < Q u / 559 := by
    by_contra! e
    have := Nat.mul_div_cancel' h
    omega
  have hy : 0 < Y u := by unfold Y; omega
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pow_pos hy) hp')

theorem no_periodic_codes {U : ℕ → ℕ} (hu : ∀ i, U (i+1) = T (U i))
    (hd : ∀ i, Digit (U i % 559)) {i j : ℕ} (hij : i < j) :
    ∃ k, U (i+k) % 559 ≠ U (j+k) % 559 := by
  have hs : StrictMono U := strictMono_nat_of_lt_succ fun n => by
    rw [hu]
    exact rise (qroot (hd n) (Nat.mod_modEq _ _).symm)
  exact distinct_tails (by decide : 1 < 559) hu (fun n => secant (hd n)) (hs hij)
end OddLift

#print axioms OddLift.realizes
#print axioms OddLift.no_periodic_codes
