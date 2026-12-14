import MagicWord.StageI.Separation

/-!
# Residue classes

The signed positions of Construction 4.5 have disjoint residues. We record the
instances of Lemma 4.6 needed for the separation of the defining relators and
for rotating the terms in an orbit.
-/

namespace MagicWord.StageI

theorem nonzero (j : ℕ) : bar (g^j) ≠ 0 := by
  have h : IsUnit g := IsUnit.of_mul_eq_one 2 g_two
  letI : Fact (Nat.Prime 487) := ⟨by norm_num⟩
  exact ((h.pow j).map bar).ne_zero

theorem no_negative (j k : ℕ) : bar (g^j) ≠ -bar (g^k) := by
  intro e
  have h (m : ℕ) : bar (g^m) ^ 243 = 1 := by
    rw [map_pow, pow_right_comm, ← g_order, pow_orderOf_eq_one, one_pow]
  have hh := h j
  rw [e, Odd.neg_pow (by exact ⟨121,rfl⟩), h] at hh
  exact (by decide : (-1 : ZMod 487) ≠ 1) hh

theorem residue_ne {j k : ℕ} (hj : j % 243 ≠ k % 243) : bar (g^j) ≠ bar (g^k) := by
  intro he
  rw [map_pow, map_pow] at he
  have hf : IsOfFinOrder (bar g) :=
    orderOf_pos_iff.mp (by rw [g_order]; decide)
  exact hj (by simpa [g_order, Nat.ModEq] using hf.pow_eq_pow_iff_modEq.mp he)

theorem same_residue (i : I) : bar (488 * i) = bar i := by
  rw [map_mul, show bar 488 = 1 by decide, one_mul]

variable {G : Type} [Group G] {R : List (F Two)} {W : F Two} {z : I → G} {v : G}

/-- The subgroup $H_c$ of §4.3. Its subscript is any representative of $c$. -/
def slice (z : I → G) (i : I) : Subgroup G :=
  Subgroup.closure {u | ∃ j, bar j = bar i ∧ z j = u}

theorem slice_mem (z : I → G) {i j : I} (e : bar j = bar i) : z j ∈ slice z i :=
  Subgroup.subset_closure ⟨j,e,rfl⟩

theorem reflect_slice (z : I → G) (i : I) : slice (iota z) (-i) = slice z i := by
  have aux (t : I → G) (a : I) : slice (iota t) (-a) ≤ slice t a := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    exact (slice t a).inv_mem (slice_mem _ (by rw [map_neg, hj, map_neg, neg_neg]))
  exact le_antisymm (aux _ _) (by simpa only [neg_neg, iota_iota] using aux (iota z) (-i))

/-- The part of a test carried by a single signed pair. -/
def component (z : I → G) (P : F Two) (u : I) : G :=
  ev (z u)⁻¹ (z (488*u))⁻¹ P

theorem component_mem (z : I → G) (P : F Two) (u : I) : component z P u ∈ slice z u :=
  ev_mem ((slice z u).inv_mem (slice_mem z rfl))
    ((slice z u).inv_mem (slice_mem z (same_residue _))) P

namespace Frame

theorem slices (h : Frame R W z v) {i j : I} (hij : bar i ≠ bar j) :
    ∀ a ∈ slice z i, ∀ b ∈ slice z j, ModComm a b := by
  intro a ha b hb
  refine closure_mod ?_ ha
  rintro _ ⟨k,hk,rfl⟩
  apply Commute.symm
  refine closure_mod ?_ hb
  rintro _ ⟨l,hl,rfl⟩
  exact h.separate (by rw [hl,hk]; exact hij.symm)

theorem component_comm (h : Frame R W z v) {P : F Two} (hp : P ∈ deep (F Two))
    {u i : I} (hne : bar u ≠ bar i) {b : G} (hb : b ∈ slice z i) :
    Commute (component z P u) b :=
  comm_der (fun _ ha => h.slices hne _ ha _ hb)
    (ev_der ((slice z u).inv_mem (slice_mem z rfl))
      ((slice z u).inv_mem (slice_mem z (same_residue _))) (der_le _ hp))

/-- Splitting the three residue classes in the arguments of $P[u]$. -/
theorem split (h : Frame R W z v) {P : F Two} (hp : P ∈ deep (F Two)) {u : I}
    (hu : bar u ≠ 0) (hn : bar u ≠ -bar u) :
    atPair z P u = component z P u * component z P (-u) := by
  have h0 : bar u ≠ bar 0 := by rwa [map_zero]
  have h1 : bar 0 ≠ bar (-u) := by rw [map_zero, map_neg]; exact (neg_ne_zero.mpr hu).symm
  have h2 : bar u ≠ bar (-u) := by rwa [map_neg]
  let M := slice z u ⊔ slice z 0
  have hM : ∀ a ∈ M, ∀ b ∈ slice z (-u), ModComm a b := by
    intro a ha b hb
    let L := (Subgroup.centralizer {MulAut.conj b}).comap MulAut.conj
    have hle : M ≤ L := sup_le
      (fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr (h.slices h2 _ hx _ hb))
      (fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr (h.slices h1 _ hx _ hb))
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle ha)
  have a : (z u)⁻¹ ∈ slice z u := (slice z u).inv_mem (slice_mem z rfl)
  have b : z 0 ∈ slice z 0 := slice_mem z rfl
  have c : (z (488*u))⁻¹ ∈ slice z u := (slice z u).inv_mem (slice_mem z (same_residue u))
  have d : (z (-(488*u)))⁻¹ ∈ slice z (-u) :=
    (slice z (-u)).inv_mem (slice_mem z (by rw [map_neg, same_residue, map_neg]))
  have e : (z (-u))⁻¹ ∈ slice z (-u) := (slice z (-u)).inv_mem (slice_mem z rfl)
  have i : slice z u ≤ M := le_sup_left
  have j : slice z 0 ≤ M := le_sup_right
  rw [atPair, N, N, ev_split hM (M.mul_mem (i a) (j b)) e (M.mul_mem (i c) (j b)) d hp,
    ev_split (h.slices h0) a b c b hp, ev_derived (Commute.refl _) (der_le _ hp), mul_one]
  simp only [component, mul_neg]

theorem split_pow (h : Frame R W z v) {P : F Two} (hp : P ∈ deep (F Two)) (n : ℕ) :
    atPair z P (g^n) = component z P (g^n) * component z P (-(g^n)) :=
  h.split hp (nonzero _) (no_negative _ _)

end Frame
end MagicWord.StageI
