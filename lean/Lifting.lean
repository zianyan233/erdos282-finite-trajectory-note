import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! Finite exact lifting of residue words for any natural-valued block return map.
The base need not be prime. No choice of a single integer for all lengths is made. -/

namespace OddLift

/-- Secants on the designated branch have invertible slope after removing the
one forced digit. This is stronger than just solvability of one congruence. -/
def Branch (M : ℕ) (T : ℕ → ℕ) (r : ℕ) : Prop :=
  r < M ∧ ∀ x y : ℕ, ∃ s : ℕ, M.Coprime s ∧
    T (r + M*x) + y*s = T (r + M*y) + x*s

def Reads (M : ℕ) (T : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | r :: rs, u => u % M = r ∧ Reads M T rs (T u)

variable {M r : ℕ} {T : ℕ → ℕ}

theorem isometry (h : Branch M T r) (x y n : ℕ) :
    T (r + M*x) ≡ T (r + M*y) [MOD M^n] ↔ x ≡ y [MOD M^n] := by
  obtain ⟨s,hs,eq⟩ := h.2 x y
  have eq' : T (r + M*x) + y*s ≡ T (r + M*y) + x*s [MOD M^n] := by rw [eq]
  constructor
  · intro H
    exact ((H.add_left_cancel eq').cancel_right_of_coprime (hs.pow_left n).gcd_eq_one).symm
  · intro H
    exact (H.symm.mul_right s).add_right_cancel eq'

theorem full_branch (h : Branch M T r) (n v : ℕ) :
    ∃ j : ℕ, j < M^n ∧ ∀ t : ℕ, T (r + M*t) ≡ v [MOD M^n] ↔ t ≡ j [MOD M^n] := by
  have hm : 0 < M^n := pow_pos (Nat.zero_lt_of_lt h.1) _
  let f : Fin (M^n) → Fin (M^n) := fun i => ⟨T (r+M*i.val) % (M^n), Nat.mod_lt _ hm⟩
  have inj : Function.Injective f := by
    intro a b e
    have hEq : T (r+M*a.val) ≡ T (r+M*b.val) [MOD M^n] := congrArg Fin.val e
    exact Fin.ext (((isometry h _ _ _).mp hEq).eq_of_lt_of_lt a.isLt b.isLt)
  obtain ⟨w, hw⟩ := Finite.surjective_of_injective inj ⟨v % (M^n), Nat.mod_lt _ hm⟩
  have he : T (r+M*w.val) ≡ v [MOD M^n] := congrArg Fin.val hw
  refine ⟨w.val, w.isLt, fun t => ?_⟩
  exact ⟨fun htv => (isometry h _ _ _).mp (htv.trans he.symm),
    fun ht => ((isometry h _ _ _).mpr ht).trans he⟩

/-- The prescribed finite itinerary is realized by exactly one full residue class. -/
theorem cylinder (hm : 0 < M) (rs : List ℕ) (good : ∀ r ∈ rs, Branch M T r) :
    ∃ j : ℕ, j < M ^ rs.length ∧ ∀ u, Reads M T rs u ↔ u ≡ j [MOD M ^ rs.length] := by
  induction rs with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    simp [Reads, Nat.ModEq, Nat.mod_one]
  | cons r rs ih =>
    have h : Branch M T r := good r (by simp)
    obtain ⟨v,_,hv⟩ := ih fun a ha => good a (by simp [ha])
    obtain ⟨j,hj,H⟩ := full_branch h rs.length v
    rw [List.length_cons, pow_succ']
    refine ⟨r+M*j, ?_, fun u => ?_⟩
    · have hb := Nat.mul_le_mul_left M (show j+1 ≤ M^rs.length from hj)
      rw [Nat.mul_succ] at hb
      have hr := h.1
      omega
    have hr : r + M*j ≡ r [MOD M] := by simp [Nat.ModEq]
    rw [Reads, hv]
    constructor
    · rintro ⟨hr',he⟩
      have hu : u = r + M*(u/M) := by rw [← hr', Nat.mod_add_div]
      rw [hu] at he ⊢
      exact (((H _).mp he).mul_left' M).add_left r
    · intro e
      have hx : u ≡ r [MOD M] := (e.of_mul_right _).trans hr
      have hr' : u%M=r := Eq.trans hx (Nat.mod_eq_of_lt h.1)
      have hu : u = r + M*(u/M) := by rw [← hr', Nat.mod_add_div]
      refine ⟨hr', ?_⟩
      rw [hu] at e ⊢
      exact (H _).mpr (Nat.ModEq.mul_left_cancel' hm.ne' (e.add_left_cancel' r))
end OddLift

#print axioms OddLift.cylinder

namespace OddLift
variable {M : ℕ} {T : ℕ → ℕ}

theorem determine {U V : ℕ → ℕ} (hu : ∀ i, U (i+1) = T (U i))
    (hv : ∀ i, V (i+1) = T (V i)) (h : ∀ i, Branch M T (U i % M))
    (eq : ∀ i, U i % M = V i % M) (n i : ℕ) :
    U i ≡ V i [MOD M^n] := by
  induction n generalizing i with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    let r := U i % M
    have u : r + M*(U i / M) = U i := Nat.mod_add_div _ _
    have v : r + M*(V i / M) = V i := by
      dsimp [r]
      rw [eq i, Nat.mod_add_div]
    have H := (isometry (h i) (U i/M) (V i/M) n).mp (by
      change T (r + M*(U i/M)) ≡ T (r + M*(V i/M)) [MOD M^n]
      rw [u, v, ← hu, ← hv]
      exact ih _)
    have w := (H.mul_left' M).add_left r
    rw [u,v,← pow_succ'] at w
    exact w

/-- An integer orbit that stays in the full branches and escapes in the real
direction can never have an eventually periodic branch code. -/
theorem distinct_tails {U : ℕ → ℕ} (hm : 1 < M)
    (hu : ∀ i, U (i+1) = T (U i)) (h : ∀ i, Branch M T (U i % M))
    {i j : ℕ} (hij : U i < U j) :
    ∃ k, U (i+k) % M ≠ U (j+k) % M := by
  by_contra! eq
  have e := determine (U := fun k => U (i+k)) (V := fun k => U (j+k))
    (fun k => hu (i+k)) (fun k => hu (j+k)) (fun k => h (i+k)) eq (U j) 0
  have hb : U j < M^(U j) :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hm _)
  exact (Nat.ne_of_lt hij) (e.eq_of_lt_of_lt (hij.trans hb) hb)
end OddLift

#print axioms OddLift.distinct_tails
