import Return

namespace OddLift

/-- Exact integer formulation. Multiplying the subtraction identity by b*n*e
avoids any use of rounded reciprocals. The final inequality excludes all earlier
denominators from being eligible at the next step. -/
structure Greedy (a b c e n : ℕ) : Prop where
  input : 0 < a ∧ a < b ∧ b % 2 = 1 ∧ a.Coprime b
  output : 0 < c ∧ c < e ∧ e % 2 = 1 ∧ c.Coprime e
  oddn : n % 2 = 1
  fits : b ≤ a*n
  least : ∀ k, k%2 = 1 → b ≤ a*k → n ≤ k
  subtraction : (a*n)*e = b*e + b*n*c
  beyond : c*n < e

theorem least_of_gap {a b n : ℕ} (h : n % 2 = 1) (gap : a*n < b+2*a)
    (k : ℕ) (hk : k%2 = 1) (fit : b ≤ a*k) : n ≤ k := by
  by_contra! ht
  have m := Nat.mul_le_mul_left a (show k+2 ≤ n by omega)
  rw [Nat.mul_add, Nat.mul_comm a 2] at m
  omega

def D (u : ℕ) := 2*u+1
def B (u : ℕ) := 3*Y u
def C (u : ℕ) := B u * D u
def E (u : ℕ) := 3698*(Q u / 559) - 3*D u

theorem base (u : ℕ) : 0 < 43 ∧ 43 < B u ∧ B u % 2 = 1 ∧ Nat.Coprime 43 (B u) := by
  refine ⟨by decide, by unfold B Y; omega, by unfold B Y; omega, ?_⟩
  have h : B u ≡ 8 [MOD 43] := by unfold Nat.ModEq B Y; omega
  rw [Nat.coprime_comm]
  change Nat.gcd (B u) 43 = 1
  rw [h.gcd_eq]
  decide

theorem middle {u r : ℕ} (hr : Digit r) (hu : u ≡ r [MOD 559]) :
    0 < 26 ∧ 26 < C u ∧ C u % 2 = 1 ∧ Nat.Coprime 26 (C u) := by
  have hoc : C u % 2 = 1 := by
    rw [C, Nat.mul_mod, (base u).2.2.1, show D u % 2 = 1 by unfold D; omega]
  have hbig : B u ≤ C u := Nat.le_mul_of_pos_right _ (by unfold D; omega)
  refine ⟨by decide, by have := (base u).2.1; omega, hoc, ?_⟩
  have m : C u ≡ C r [MOD 13] :=
    ((((hu.mul_left 86).add_right 17).mul_left 3).mul ((hu.mul_left 2).add_right 1)).of_dvd
      (by decide : 13 ∣ 559)
  rw [Nat.coprime_comm, show 26 = 2*13 by decide, Nat.coprime_mul_iff_right]
  have p : C u ≡ 1 [MOD 2] := hoc
  constructor
  · exact p.gcd_eq.trans (by decide)
  · change (C u).gcd 13 = 1
    rw [m.gcd_eq]
    rcases hr with rfl|rfl|rfl|rfl <;> decide

theorem ret {u : ℕ} (h : 559 ∣ Q u) : 26*E u = C u+43 := by
  have e : 26*(3698*(Q u / 559)) = C u + 43 + 26*(3*D u) := by
    calc
      _ = 172*(559*(Q u / 559)) := by ring
      _ = 172*Q u := by rw [Nat.mul_div_cancel' h]
      _ = _ := by unfold C B Y D Q; ring
  rw [E,Nat.mul_sub,e,Nat.add_sub_cancel]

theorem den_return {u : ℕ} (h : 559 ∣ Q u) : B (T u) = C u * E u := by
  apply Nat.mul_left_cancel (show 0 < 26 by decide)
  rw [Nat.mul_left_comm, ret h]
  unfold B C B T Y D
  calc
    _ = 78*(86*u+17) + 12*(86*u+17)^2*(559*(Q u/559)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' h]; unfold Q; ring

theorem two_steps {u r : ℕ} (hr : Digit r) (hu : u ≡ r [MOD 559]) :
    Greedy 43 (B u) 26 (C u) (3*D u) ∧ Greedy 26 (C u) 43 (B (T u)) (E u) := by
  have h := qroot hr hu
  have hd : 3*D u%2=1 := by unfold D; omega
  have hret := ret h
  have he : E u % 2 = 1 := by unfold E D at *; omega
  have hc := middle hr hu
  have leg : 43*(3*D u) = B u+78 := by unfold D B Y; omega
  have hpos : 0 < u := by
    by_contra! h0
    have : u = 0 := by omega
    subst u
    exact (by decide : ¬559 ∣ Q 0) h
  have huge : 78 < B u := by unfold B Y; omega
  have hcb : B u ≤ C u := Nat.le_mul_of_pos_right _ (by unfold D; omega)
  constructor
  · refine ⟨base u, hc, hd, by omega, least_of_gap hd (by omega), ?_, ?_⟩
    · rw [leg]; unfold C; ring
    · unfold C
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right huge (by unfold D; omega)
  · refine ⟨hc, base _, he, by omega, least_of_gap he (by omega), ?_, ?_⟩
    · rw [hret, den_return h]; ring
    · rw [den_return h]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

def Alternates : ℕ → ℕ → Prop
  | 0, u => 0 < 43 ∧ 43 < B u ∧ B u % 2 = 1 ∧ Nat.Coprime 43 (B u)
  | k+1, u => Greedy 43 (B u) 26 (C u) (3*D u) ∧
    Greedy 26 (C u) 43 (B (T u)) (E u) ∧ Alternates k (T u)

theorem reads_alternates (rs : List ℕ) (h : ∀ r ∈ rs, Digit r) (u : ℕ)
    (hu : Reads 559 T rs u) : Alternates rs.length u := by
  induction rs generalizing u with
  | nil => exact base u
  | cons r rs ih =>
    rw [Reads] at hu
    have hr := h r (by simp)
    have ts := two_steps hr (show u ≡ r [MOD 559] from
      hu.1.trans (Nat.mod_eq_of_lt (digit_props hr).1).symm)
    exact ⟨ts.1, ts.2, ih (fun a ha => h a (by simp [ha])) _ hu.2⟩

/-- Each word has a unique residue class of input parameters; all positive
rationals in this class actually follow the required pair of reduced numerators. -/
theorem itinerary (rs : List ℕ) (h : ∀ r ∈ rs, Digit r) :
    ∃ j : ℕ, j < 559 ^ rs.length ∧
      (∀ u, Reads 559 T rs u ↔ u ≡ j [MOD 559 ^ rs.length]) ∧
      ∀ u, u ≡ j [MOD 559 ^ rs.length] → Alternates rs.length u := by
  obtain ⟨j,hj,hp⟩ := realizes rs h
  exact ⟨j,hj,hp,fun u hu => reads_alternates rs h u ((hp u).mpr hu)⟩

theorem arbitrary_length (n : ℕ) : ∃ u : ℕ, Alternates n u := by
  have h : ∀ r ∈ List.replicate n 59, Digit r := by
    intro r hr
    exact Or.inl (List.mem_replicate.mp hr).2
  obtain ⟨j,_,_,hj⟩ := itinerary _ h
  simpa using (show ∃ u, Alternates (List.replicate n (59 : ℕ)).length u from
    ⟨j,hj j (Nat.ModEq.refl _)⟩)
end OddLift

#print axioms OddLift.itinerary
#print axioms OddLift.arbitrary_length
