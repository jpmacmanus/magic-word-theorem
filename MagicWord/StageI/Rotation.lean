import MagicWord.StageI.Isolation

/-!
# Restoring rotation invariance

The last step of Lemma 4.8 and the final assertion of Lemma 4.4. Once the
exceptional test vanishes at both orientations, rotation cycles each triple
of pairwise commuting factors. Comparing two ways of shifting by $ω$ then
kills the parser word.
-/

namespace MagicWord.StageI

variable {G : Type} [Group G] {R : List (F Two)} {W P : F Two} {z : I → G} {v : G}

private theorem ActsAs.comm {H : Subgroup G} {a u : G} (h : ActsAs H a 1) (hu : u ∈ H) :
    Commute a u := by
  have e := h.eq _ hu
  rw [map_one, MulAut.one_apply, MulAut.conj_apply] at e
  exact mul_inv_eq_iff_eq_mul.mp e

namespace Frame

theorem off_comm (h : Frame R W z v) (hp : P ∈ deep (F Two)) (j k : ℕ)
    (hne : j % 243 ≠ k % 243) :
    Commute (atPair z P (g^j)) (atPair z P (g^k)) := by
  rw [h.split_pow hp k]
  exact ((h.away hp (.inl rfl) hne).comm (component_mem _ _ _)).mul_right
    ((h.away hp (.inr rfl) hne).comm (component_mem _ _ _))

theorem rotate_orbit (h : Frame R W z v) (hp : P ∈ deep (F Two)) (j : ℕ) :
    orbit (fun i => z (ω*i)) P (g^j) = orbit z P (g^j) := by
  have e (u : I) : atPair (fun i => z (ω*i)) P u = atPair z P (ω*u) := by
    simp only [atPair, N, mul_zero, mul_neg, mul_left_comm ω 488]
  have e3 : ω*(ω*(ω*g^j)) = g^j := by
    rw [← mul_assoc, ← mul_assoc, ← sq, ← pow_succ, omega_cube, one_mul]
  rw [orbit, orbit, e, e, e, e3, mul_assoc (atPair z _ (g^j)), omega_def,
    ← pow_add, ← pow_add]
  exact ((h.off_comm hp j _ (by omega)).mul_right (h.off_comm hp j _ (by omega))).symm.eq

variable (hs : ∀ t : I → G, Frame R W t v →
  ev (t 0)⁻¹ (t 487)⁻¹ (star W) = 1 ∧ ev (t 0) (t 487) (star W) = 1)

include hs

theorem star_pair (h : Frame R W z v) : atPair z (star W) 1 = 1 := by
  have h1 : component z (star W) 1 = 1 := by
    simpa only [component, zero_add, mul_one, show (487:I)+1 = 488 by decide]
      using (hs _ (h.tau 1)).1
  have h2 : component z (star W) (-1) = 1 := by
    simpa only [component, iota, zero_add, mul_neg, mul_one, show (487:I)+1 = 488 by decide]
      using (hs _ (h.reflect.tau 1)).2
  rw [h.split (star_deep _) (by decide) (by decide), h1, h2, one_mul]

theorem rotate_plus (h : Frame R W z v) :
    Dplus R W (fun i => z (ω*i)) = Dplus R W z := by
  have ht : Frame R W (fun i => z (ω*i)) v := h.sigma 39447
  rw [Dplus, Dplus, ht.star_pair hs, h.star_pair hs]
  apply congrArg (fun a : List G => a.prod * 1)
  apply List.map_congr_left
  rintro ⟨P,j⟩ hj
  have hp : P ∈ tests R := by
    rw [show P = _ from List.fst_eq_of_mem_zipIdx hj]
    apply List.getElem_mem
  exact h.rotate_orbit (tests_deep hp) j

theorem rotate (h : Frame R W z v) :
    D R W (fun i => z (ω*i)) = D R W z := by
  have e : iota (fun i => z (ω*i)) = fun i => iota z (ω*i) := by ext; simp [iota]
  rw [D, D, h.rotate_plus hs, e, h.reflect.rotate_plus hs]

/-- The two translations in Lemma 4.4 imply $v^{2(ω-1)}=1$. -/
theorem conclude (h : Frame R W z v) : v = 1 := by
  have hr := (h.tau ω).rotate hs
  have ht : Frame R W (fun i => z (ω*i)) v := h.sigma 39447
  have he := ht.nextD
  simp only [mul_add, mul_one, h.rotate hs] at he
  have hu := hr.symm.trans he
  have hn : (↑(78152 : ℕ) : I) = ω := by rw [omega_val]; rfl
  have hi := h.iterateD 78152
  rw [hn] at hi
  have hw := mul_left_cancel (hi.symm.trans hu)
  rw [inv_pow, inv_inj, ← pow_mul] at hw
  have hd : v ^ 156302 = 1 := by
    apply mul_right_cancel (b := v^2)
    rw [one_mul, ← pow_add]
    exact hw
  have hdiv : orderOf v ∣ Nat.gcd 156302 p :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hd) (orderOf_dvd_iff_pow_eq_one.mpr h.pow)
  rw [show Nat.gcd 156302 p = 1 by decide, Nat.dvd_one, orderOf_eq_one_iff] at hdiv
  exact hdiv

end Frame
end MagicWord.StageI
