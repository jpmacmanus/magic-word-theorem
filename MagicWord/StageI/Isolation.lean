import MagicWord.StageI.Local

/-!
# Isolating a test modulo the centre

For a chosen factor $P[u]$ compare $D_+$ with its reflected image on the
slice of $u$, then move the pair $(u,(1+p)u)$ to $(0,p)$.
-/

namespace MagicWord.StageI.Frame

variable {G : Type} [Group G] {R : List (F Two)} {W P : F Two} {z : I → G} {v : G}

theorem on_generators (h : Frame R W z v) {f t : MulAut G}
    (he : ∀ j, f (z j) = t (z j)) : f = t := by
  ext a
  have ha : a ∈ Subgroup.closure (Set.range z) := by rw [h.span]; trivial
  induction ha using Subgroup.closure_induction with
  | mem a ha => obtain ⟨j,rfl⟩ := ha; exact he j
  | one => rw [map_one,map_one]
  | mul u w _ _ hu hw => rw [map_mul, map_mul, hu, hw]
  | inv u _ hu => rw [map_inv, map_inv, hu]

theorem isolate_at (h : Frame R W z v) (hr : R.length ≤ 26)
    (l r : List (F Two)) (he : tests R = l ++ P :: r) :
    let u := g^(1+l.length)
    MulAut.conj (component z P u) = MulAut.conj (component (iota z) P (-u)) := by
  let u := g^(1+l.length)
  have hp : P ∈ deep (F Two) := tests_deep (R := R) (by rw [he]; simp)
  have h1 : ActsAs (slice z u) (Dplus R W z) (component z P u) :=
    h.local_action hr l r he (.inl rfl)
  have h2 := h.reflect.local_action hr l r he (i := -u) (.inr rfl)
  rw [reflect_slice] at h2
  have eq := conj_one_of_central h.central_D
  rw [D, map_mul, map_inv, mul_inv_eq_one] at eq
  apply h.on_generators
  intro j
  by_cases hj : bar j = bar u
  · rw [← h1.eq _ (slice_mem _ hj), ← h2.eq _ (slice_mem _ hj), eq]
  · have h3 := h.component_comm hp (Ne.symm hj) (slice_mem z (j := j) rfl)
    have h4 : z j ∈ slice (iota z) (-j) := by rw [reflect_slice]; exact slice_mem z rfl
    have h5 := h.reflect.component_comm hp (u := -u)
      (by rw [map_neg, map_neg]; exact fun e => (Ne.symm hj) (neg_injective e)) h4
    change MulAut.conj (component z P u) (z j) =
      MulAut.conj (component (iota z) P (-u)) (z j)
    rw [MulAut.conj_apply, MulAut.conj_apply, h3.eq, h5.eq,
        mul_inv_cancel_right, mul_inv_cancel_right]

/-- The key comparison for $S_i,S_i^x,S_i^y$ in Lemma 4.8. -/
theorem isolate (h : Frame R W z v) (hr : R.length ≤ 26) (hp : P ∈ tests R) :
    MulAut.conj (ev (z 0)⁻¹ (z 487)⁻¹ P) = MulAut.conj (ev (z 0) (z 487) P) := by
  obtain ⟨l,r,he⟩ := List.append_of_mem hp
  have hl := tests_length R
  rw [he, List.length_append, List.length_cons] at hl
  let n := 118341 - (1+l.length)
  have hs := ((h.tau (-1)).sigma n).isolate_at hr l r he
  have hu : g^n * g^(1+l.length) = 1 := by
    rw [← pow_add, show n + (1+l.length) = 118341 by dsimp [n]; omega, g_period]
  have hv : g^n * (488 * g^(1+l.length)) = 488 := by rw [mul_left_comm, hu, mul_one]
  simpa only [component, iota, mul_neg, neg_neg, hu, hv, add_neg_cancel,
    show (488 : I) + -1 = 487 by decide, inv_inv] using hs

end MagicWord.StageI.Frame
