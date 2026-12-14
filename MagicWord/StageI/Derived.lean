import MagicWord.Basic

/-!
# Commuting modulo the centre

The inner automorphism map lets us work in $G/Z(G)$ without taking any
quotients. We prove the two-factor case of Lemma 4.7. Two applications
suffice for each of the factors in Construction 4.5.
-/

namespace MagicWord.StageI
open scoped commutatorElement

variable {G : Type} [Group G] {a b c d : G} {H K : Subgroup G}

abbrev der (H : Subgroup G) := ⁅H,H⁆
abbrev deep (G : Type) [Group G] : Subgroup G := der (commutator G)

theorem der_le (H : Subgroup G) : der H ≤ H := by
  refine Subgroup.commutator_le.mpr fun x hx y hy => ?_
  exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)

theorem der_mono (h : H ≤ K) : der H ≤ der K := Subgroup.commutator_mono h h

theorem ev_mem (ha : a ∈ H) (hb : b ∈ H) (P : F Two) : ev a b P ∈ H := by
  induction P using FreeGroup.induction_on with
  | C1 => simpa only [map_one] using H.one_mem
  | of i => cases i <;> simp [ev, ha, hb]
  | inv_of i ih => rw [map_inv]; exact H.inv_mem ih
  | mul u v hu hv => rw [map_mul]; exact H.mul_mem hu hv

theorem ev_der (ha : a ∈ H) (hb : b ∈ H) {P : F Two} (hp : P ∈ commutator (F Two)) :
    ev a b P ∈ der H := by
  have he : (⊤ : Subgroup (F Two)).map (ev a b) ≤ H := by
    rintro _ ⟨w, _, rfl⟩
    exact ev_mem ha hb w
  have h := Subgroup.mem_map_of_mem (ev a b) hp
  rw [commutator_def, Subgroup.map_commutator] at h
  exact der_mono he h

/-- Equality modulo the centre preserves the value of a commutator in the group. -/
theorem comm_eq_of_conj (h : MulAut.conj a = MulAut.conj c)
    (h' : MulAut.conj b = MulAut.conj d) : ⁅a,b⁆ = ⁅c,d⁆ := by
  have one {r s : G} (e : MulAut.conj r = MulAut.conj s) (u : G) :
      ⁅r,u⁆ = ⁅s,u⁆ := by
    change (MulAut.conj r) u * u⁻¹ = (MulAut.conj s) u * u⁻¹
    rw [e]
  rw [one h, ← inv_inj, commutatorElement_inv, commutatorElement_inv, one h']

abbrev ModComm (a b : G) := Commute (MulAut.conj a) (MulAut.conj b)

theorem comm_der (h : ∀ u ∈ H, ModComm u b) (ha : a ∈ der H) : Commute a b := by
  suffices der H ≤ Subgroup.centralizer {b} from
    Subgroup.mem_centralizer_singleton_iff.mp (this ha)
  refine Subgroup.commutator_le.mpr fun u hu v hv => ?_
  have hconj (w : G) (hw : w ∈ H) : MulAut.conj (b * w * b⁻¹) = MulAut.conj w := by
    rw [map_mul, map_mul, map_inv, (h w hw).symm.eq, mul_inv_cancel_right]
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact (mul_inv_eq_iff_eq_mul.mp ((conjugate_commutatorElement u v b).trans
    (comm_eq_of_conj (hconj _ hu) (hconj _ hv)))).symm

theorem closure_mod {s : Set G} (h : ∀ u ∈ s, ModComm u b)
    (ha : a ∈ Subgroup.closure s) : ModComm a b := by
  have hle : Subgroup.closure s ≤
      (Subgroup.centralizer {MulAut.conj b}).comap MulAut.conj :=
    (Subgroup.closure_le _).mpr fun u hu => Subgroup.mem_centralizer_singleton_iff.mpr (h u hu)
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle ha)

theorem rearrange (h : Commute b c) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc, ← mul_assoc b, h.eq, mul_assoc c, mul_assoc]

theorem ev_split_mod (h : ∀ u ∈ H, ∀ v ∈ K, ModComm u v)
    (ha : a ∈ H) (hb : b ∈ K) (hc : c ∈ H) (hd : d ∈ K) (P : F Two) :
    MulAut.conj (ev (a*b) (c*d) P) = MulAut.conj (ev a c P) * MulAut.conj (ev b d P) := by
  induction P using FreeGroup.induction_on with
  | C1 => simp
  | of i => cases i <;> simp [ev]
  | inv_of i ih =>
    rw [map_inv, map_inv, ih, mul_inv_rev, map_inv, map_inv, map_inv, map_inv]
    exact ((h _ (ev_mem ha hc _) _ (ev_mem hb hd _)).inv_left.inv_right).symm.eq
  | mul u v hu hv =>
    rw [map_mul, map_mul, hu, hv, map_mul, map_mul, map_mul, map_mul]
    exact rearrange (h _ (ev_mem ha hc v) _ (ev_mem hb hd u)).symm

private theorem comm_split {r s t u : G}
    (h₁ : Commute r s) (h₂ : Commute r u) (h₃ : Commute t s) (h₄ : Commute t u) :
    ⁅r * s,t * u⁆ = ⁅r,t⁆ * ⁅s,u⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  rw [rearrange h₃.symm, h₁.inv_left.inv_right.symm.eq, h₄.inv_left.inv_right.symm.eq,
      rearrange (h₁.mul_right h₂).inv_left.symm,
      rearrange ((h₃.mul_right h₄).mul_right h₃.inv_right).inv_left.symm]

theorem ev_split (h : ∀ u ∈ H, ∀ v ∈ K, ModComm u v)
    (ha : a ∈ H) (hb : b ∈ K) (hc : c ∈ H) (hd : d ∈ K)
    {P : F Two} (hp : P ∈ deep (F Two)) :
    ev (a*b) (c*d) P = ev a c P * ev b d P := by
  have comm (u : F Two) (hu : u ∈ commutator (F Two)) (v : F Two) :
      Commute (ev a c u) (ev b d v) :=
    comm_der (fun _ hx => h _ hx _ (ev_mem hb hd _)) (ev_der ha hc hu)
  unfold deep der at hp
  rw [Subgroup.commutator_def] at hp
  induction hp using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    rw [map_commutatorElement, map_commutatorElement, map_commutatorElement]
    exact (comm_eq_of_conj (by rw [map_mul]; exact ev_split_mod h ha hb hc hd u)
      (by rw [map_mul]; exact ev_split_mod h ha hb hc hd v)).trans
        (comm_split (comm _ hu _) (comm _ hu _) (comm _ hv _) (comm _ hv _))
  | one => simp
  | mul u v hu hv iu iv =>
    rw [map_mul, iu, iv, map_mul, map_mul]
    exact rearrange (comm v (der_le _ hv) u).symm
  | inv u hu iu =>
    rw [map_inv, iu, map_inv, map_inv, mul_inv_rev]
    exact (comm u (der_le _ hu) u).inv_left.inv_right.symm.eq

end MagicWord.StageI
