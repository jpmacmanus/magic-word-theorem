import MagicWord.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.OrderOfElement

/-!
# The central identification and amalgamation of Lemma 5.4

First perform the central identification inside the semidirect product. We
check directly that the cyclic subgroup being killed meets each factor
trivially. Then Mathlib's normal form theorem supplies the embeddings into
the amalgamated free product.
-/

namespace MagicWord.StageII

open SemidirectProduct

/-- Binary specialisation of Mathlib's indexed amalgamated free product. -/
theorem amalgam_embeddings {A B C : Type} [Group A] [Group B] [Group C]
    (l : C →* A) (r : C →* B) (hl : Function.Injective l) (hr : Function.Injective r) :
    ∃ (M : Type) (_ : Group M) (a : A →* M) (b : B →* M),
      Function.Injective a ∧ Function.Injective b ∧ ∀ t, a (l t) = b (r t) := by
  let U : Bool → Type := fun i => cond i B A
  letI : ∀ i, Group (U i) := fun i => by
    cases i
    · exact (inferInstance : Group A)
    · exact (inferInstance : Group B)
  let φ : (i : Bool) → C →* U i := fun i => by
    cases i
    · exact l
    · exact r
  have hφ : ∀ i, Function.Injective (φ i) := by
    rintro (_ | _)
    · exact hl
    · exact hr
  refine ⟨Monoid.PushoutI φ, inferInstance, Monoid.PushoutI.of (φ := φ) false,
    Monoid.PushoutI.of (φ := φ) true, Monoid.PushoutI.of_injective hφ false,
    Monoid.PushoutI.of_injective hφ true, fun t => ?_⟩
  exact (Monoid.PushoutI.of_apply_eq_base φ false t).trans
    (Monoid.PushoutI.of_apply_eq_base φ true t).symm

variable {K J₀ J : Type} [Group K] [Group J₀] [Group J]

private theorem central_identification (α : J₀ →* MulAut K) (η : K) (f : J₀)
    (he : orderOf η = orderOf f) (hcη : ∀ k, Commute η k) (hcf : ∀ j, Commute f j)
    (hfix : ∀ j, α j η = η) (htriv : α f = 1) :
    ∃ (N : Type) (_ : Group N) (k : K →* N) (j : J₀ →* N),
      Function.Injective k ∧ Function.Injective j ∧ k η = j f ∧
      ∀ u v, k (α u v) = j u * k v * (j u)⁻¹ := by
  let t : K ⋊[α] J₀ := inl η * (inr f)⁻¹
  have hl : (inl η : K ⋊[α] J₀) ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]
    intro a
    ext <;> simp [hfix, (hcη a.left).eq]
  have hr : (inr f : K ⋊[α] J₀) ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]
    intro a
    ext <;> simp [htriv, (hcf a.right).eq]
  let L := Subgroup.zpowers t
  have hc : L ≤ Subgroup.center _ :=
    Subgroup.zpowers_le.mpr ((Subgroup.center _).mul_mem hl ((Subgroup.center _).inv_mem hr))
  haveI : L.Normal := by
    constructor
    intro x hx g
    rw [Subgroup.mem_center_iff.mp (hc hx), mul_inv_cancel_right]
    exact hx
  let q := QuotientGroup.mk' L
  have coords {x : K ⋊[α] J₀} (hx : q x = 1) :
      ∃ n : ℤ, η ^ n = x.left ∧ (f ^ n)⁻¹ = x.right := by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff x).mp hx)
    have hcomm : Commute (inl η : K ⋊[α] J₀) (inr f) :=
      Subgroup.mem_center_iff.mp hr _
    unfold t at hn
    rw [hcomm.inv_right.mul_zpow, inv_zpow, ← map_zpow, ← map_zpow, ← map_inv,
      ← mk_eq_inl_mul_inr] at hn
    exact ⟨n, congrArg SemidirectProduct.left hn, congrArg SemidirectProduct.right hn⟩
  have powers (n : ℤ) : η ^ n = 1 ↔ f ^ n = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, he]
  refine ⟨(K ⋊[α] J₀) ⧸ L, inferInstance, q.comp inl, q.comp inr, ?_, ?_, ?_, ?_⟩
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨n, h₁, h₂⟩ := coords hx
    exact h₁.symm.trans ((powers n).mpr (inv_eq_one.mp h₂))
  · apply (injective_iff_map_eq_one _).mpr
    intro x hx
    obtain ⟨n, h₁, h₂⟩ := coords hx
    exact h₂.symm.trans (inv_eq_one.mpr ((powers n).mp h₁))
  · change q (inl η) = q (inr f)
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff t).mpr (Subgroup.mem_zpowers t)
  · intro u v
    simp only [MonoidHom.comp_apply, inl_aut, map_mul, map_inv]

/-- The central element to identify with $η$ is supplied as $f$.
In the notation of the paper the application uses $s^{2λ}$. -/
theorem amalgamate (α : J₀ →* MulAut K) (i : J₀ →* J) (hi : Function.Injective i)
    (η : K) (f : J₀) (hη : orderOf η = p) (hf : orderOf f = p)
    (hcη : ∀ k, Commute η k) (hcf : ∀ j, Commute f j) (hfix : ∀ j, α j η = η) (htriv : α f = 1) :
    ∃ (M : Type) (_ : Group M) (k : K →* M) (j : J →* M),
      Function.Injective k ∧ k η = j (i f) ∧ ∀ u v, k (α u v) = j (i u) * k v * (j (i u))⁻¹ := by
  obtain ⟨N, iN, k, j₀, hk, hj, he, hα⟩ :=
    central_identification α η f (hη.trans hf.symm) hcη hcf hfix htriv
  obtain ⟨M, iM, l, j, hl, _, e⟩ := amalgam_embeddings j₀ i hj hi
  refine ⟨M, iM, l.comp k, j, hl.comp hk, ?_, ?_⟩
  · rw [MonoidHom.comp_apply, he, e]
  · intro u v
    rw [MonoidHom.comp_apply, hα, map_mul, map_mul, map_inv, e, MonoidHom.comp_apply]

end MagicWord.StageII
