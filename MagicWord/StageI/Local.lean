import MagicWord.StageI.Residues

/-!
# The action of individual factors on a residue class

We collect factors in Lemma 4.8 by comparing their conjugation actions on
$H_c$. This does not require fixing a permutation of the product.
-/

namespace MagicWord.StageI

variable {G : Type} [Group G] {H : Subgroup G} {a b c d : G}

/-- On $H$, conjugation by $a$ acts as conjugation by $b ∈ H$. -/
structure ActsAs (H : Subgroup G) (a b : G) : Prop where
  mem : b ∈ H
  eq : ∀ u ∈ H, MulAut.conj a u = MulAut.conj b u

namespace ActsAs

theorem self (ha : a ∈ H) : ActsAs H a a := ⟨ha, fun _ _ => rfl⟩

theorem trivial (ha : ∀ u ∈ H, Commute a u) : ActsAs H a 1 := by
  refine ⟨H.one_mem, ?_⟩
  intro u hu
  simp only [map_one, MulAut.one_apply, MulAut.conj_apply, (ha _ hu).eq, mul_inv_cancel_right]

theorem mul (ha : ActsAs H a b) (hc : ActsAs H c d) : ActsAs H (a*c) (b*d) := by
  refine ⟨H.mul_mem ha.mem hc.mem, ?_⟩
  intro u hu
  rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, hc.eq _ hu, ha.eq]
  exact H.mul_mem (H.mul_mem hc.mem hu) (H.inv_mem hc.mem)

theorem prod {l : List G} (h : ∀ u ∈ l, ActsAs H u 1) : ActsAs H l.prod 1 := by
  induction l with
  | nil => exact self H.one_mem
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    simpa only [List.prod_cons, one_mul] using ha.mul (ih fun u hu => h u (.tail _ hu))

end ActsAs

namespace Frame

variable {R : List (F Two)} {W P : F Two} {z : I → G} {v : G}

/-- Either signed position may be chosen as the active one. -/
theorem active (h : Frame R W z v) (hp : P ∈ deep (F Two)) {i : I} {n : ℕ}
    (hi : i = g^n ∨ i = -(g^n)) :
    ActsAs (slice z i) (atPair z P (g^n)) (component z P i) := by
  rw [h.split_pow hp]
  have hn : bar (g^n) ≠ bar (-(g^n)) := by rw [map_neg]; exact no_negative _ _
  rcases hi with rfl | rfl
  · simpa only [mul_one] using (ActsAs.self (component_mem z P (g^n))).mul
      (ActsAs.trivial fun _ hb => h.component_comm hp hn.symm hb)
  · simpa only [one_mul] using (ActsAs.trivial fun _ hb => h.component_comm hp hn hb).mul
      (ActsAs.self (component_mem z P (-(g^n))))

theorem away (h : Frame R W z v) (hp : P ∈ deep (F Two)) {i : I} {n k : ℕ}
    (hi : i = g^n ∨ i = -(g^n)) (hk : k % 243 ≠ n % 243) :
    ActsAs (slice z i) (atPair z P (g^k)) 1 := by
  rw [h.split_pow hp]
  have h1 : bar (g^k) ≠ bar i := by
    rcases hi with rfl | rfl
    · exact residue_ne hk
    · rw [map_neg]; exact no_negative _ _
  have h2 : bar (-(g^k)) ≠ bar i := by
    rw [map_neg]
    rcases hi with rfl | rfl
    · exact (no_negative _ _).symm
    · rw [map_neg]; exact fun hh => residue_ne hk (neg_injective hh)
  exact ActsAs.trivial fun _ hb => (h.component_comm hp h1 hb).mul_left
    (h.component_comm hp h2 hb)

theorem active_orbit (h : Frame R W z v) (hp : P ∈ deep (F Two)) {i : I} {n : ℕ}
    (hi : i = g^n ∨ i = -(g^n)) :
    ActsAs (slice z i) (orbit z P (g^n)) (component z P i) := by
  rw [orbit, omega_def, ← pow_add, ← pow_add]
  simpa only [mul_one] using ((h.active hp hi).mul
    (h.away hp (k := 39447+n) hi (by omega))).mul
    (h.away hp (k := 39447+(39447+n)) hi (by omega))

theorem away_orbit (h : Frame R W z v) (hp : P ∈ deep (F Two)) {i : I} {n k : ℕ}
    (hi : i = g^n ∨ i = -(g^n)) (hn : n ≤ 78) (hk : k ≤ 78) (hne : k ≠ n) :
    ActsAs (slice z i) (orbit z P (g^k)) 1 := by
  rw [orbit, omega_def, ← pow_add, ← pow_add]
  simpa only [one_mul] using ((h.away hp (k := k) hi (by omega)).mul
    (h.away hp (k := 39447+k) hi (by omega))).mul
    (h.away hp (k := 39447+(39447+k)) hi (by omega))

theorem away_list (h : Frame R W z v) {i : I} {n : ℕ}
    (hi : i = g^n ∨ i = -(g^n)) (hn : n ≤ 78)
    (l : List (F Two)) (hl : ∀ w ∈ l, w ∈ tests R)
    (k : ℕ) (hk : k + l.length ≤ 79) (hne : k + l.length ≤ n ∨ n < k) :
    ActsAs (slice z i)
      ((l.zipIdx k).map fun t => orbit z t.1 (g ^ t.2)).prod 1 := by
  apply ActsAs.prod
  intro u hu
  obtain ⟨⟨P,j⟩, hj, rfl⟩ := List.mem_map.mp hu
  have hp : P ∈ l := by
    rw [show P = _ from List.fst_eq_of_mem_zipIdx hj]
    apply List.getElem_mem
  obtain ⟨h1,h2,_⟩ := List.mem_zipIdx hj
  exact h.away_orbit (tests_deep (hl _ hp)) hi hn (k := j) (by omega) (by omega)

theorem local_action (h : Frame R W z v) (hr : R.length ≤ 26)
    (l r : List (F Two)) (he : tests R = l ++ P :: r) {i : I}
    (hi : i = g^(1+l.length) ∨ i = -(g^(1+l.length))) :
    ActsAs (slice z i) (Dplus R W z) (component z P i) := by
  have hl := tests_length R
  rw [he, List.length_append, List.length_cons] at hl
  have ht : P ∈ tests R := by rw [he]; simp
  have hpre := h.away_list hi (by omega) l
    (fun u hu => by rw [he]; simp [hu]) 1 (by omega) (by omega)
  have hmid := h.active_orbit (tests_deep ht) hi
  have hpost := h.away_list hi (by omega) r
    (fun u hu => by rw [he]; simp [hu]) (1+l.length+1) (by omega) (by omega)
  have hs := h.away (star_deep W) hi (k := 0) (by omega)
  rw [Dplus, he, List.zipIdx_append, List.zipIdx_cons, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons]
  simpa only [one_mul, mul_one, pow_zero] using (hpre.mul (hmid.mul hpost)).mul hs

end Frame
end MagicWord.StageI
