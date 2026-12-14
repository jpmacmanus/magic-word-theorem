import MagicWord.StageI.Derived

/-!
# Central extensions in the proof of Theorem 6.2

The composite of two central extensions need not be central. Its kernel
does centralise the derived subgroup, so one can pull the composite back
to any subgroup of the derived subgroup of the target.
-/

namespace MagicWord.CentralCover

open scoped commutatorElement

variable {G B K H : Type} [Group G] [Group B] [Group K] [Group H]

/-- Transport the witnessing subgroup along an injective homomorphism. -/
theorem map (h : CentralCover B K) (f : K →* H) (hf : Function.Injective f) :
    CentralCover B H := by
  obtain ⟨L, π, hπ, hc⟩ := h
  let i := f.comp L.subtype
  let e : L ≃* i.range := MonoidHom.ofInjective (hf.comp L.subtype_injective)
  refine ⟨i.range, π.comp e.symm.toMonoidHom, hπ.comp e.symm.surjective, ?_⟩
  intro n hn
  have he : e.symm n ∈ π.ker := hn
  refine Subgroup.mem_center_iff.mpr fun x => e.symm.injective ?_
  rw [map_mul, map_mul, Subgroup.mem_center_iff.mp (hc he)]

/-- Restrict an epimorphism onto its image to the preimage of a subgroup. -/
theorem restrict (π : K →* B) (hc : π.ker ≤ Subgroup.center K)
    (f : G →* B) (hf : Function.Injective f) (hr : f.range ≤ π.range) :
    CentralCover G K := by
  let M := f.range.comap π
  let ψ : M →* G := (MonoidHom.ofInjective hf).symm.toMonoidHom.comp (π.subgroupComap f.range)
  have he (m : M) : f (ψ m) = π m := MonoidHom.apply_ofInjective_symm hf _
  refine ⟨M, ψ, ?_, ?_⟩
  · intro g
    have hg : f g ∈ f.range := ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := hr hg
    have hmem : k ∈ M := show π k ∈ f.range from hk.symm ▸ hg
    exact ⟨⟨k, hmem⟩, hf ((he _).trans hk)⟩
  · intro n hn
    have hker : n.val ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← he, MonoidHom.mem_ker.mp hn, map_one]
    exact Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hc hker) x.val)

/-- The kernel of the composite centralises the derived subgroup of its domain. -/
private theorem central_on_derived (π : K →* B) (β : H →* K)
    (hπ : π.ker ≤ Subgroup.center K) (hβ : β.ker ≤ Subgroup.center H) :
    ((π.comp β).comp (commutator H).subtype).ker ≤ Subgroup.center (commutator H) := by
  intro n hn
  have hc : β n.val ∈ Subgroup.center K := hπ hn
  refine Subgroup.mem_center_iff.mpr fun x => Subtype.ext ?_
  change x.val * n.val = n.val * x.val
  refine (StageI.comm_der (H := ⊤) ?_ x.property).eq
  intro y _
  have hz : ⁅y, n.val⁆ ∈ Subgroup.center H := by
    apply hβ
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hc _
  rw [StageI.ModComm, ← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  ext u
  change ⁅y, n.val⁆ * u * ⁅y, n.val⁆⁻¹ = u
  rw [← Subgroup.mem_center_iff.mp hz, mul_inv_cancel_right]

/-- Restricting a central extension to a preimage preserves centrality. -/
private theorem comap_central (π : K →* B) (hc : π.ker ≤ Subgroup.center K)
    (L : Subgroup B) : (π.subgroupComap L).ker ≤ Subgroup.center (L.comap π) := by
  intro n hn
  have hker : n.val ∈ π.ker := congrArg Subtype.val (MonoidHom.mem_ker.mp hn)
  exact Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (Subgroup.mem_center_iff.mp (hc hker) x.val)

/-- Passage from the two successive central covers to the cover of the input group.
This is the last paragraph of the proof of Theorem 6.2. -/
theorem twice (h : CentralCover B K) (j : CentralCover K H) (f : G →* B)
    (hf : Function.Injective f) (hd : f.range ≤ commutator B) : CentralCover G H := by
  obtain ⟨L, π, hπ, cπ⟩ := h
  obtain ⟨J, β, hβ, cβ⟩ := j
  let M := L.comap β
  let α : M →* L := β.subgroupComap L
  let r : M →* B := π.comp α
  have hr : Function.Surjective r := hπ.comp (β.subgroupComap_surjective_of_surjective L hβ)
  have he : (r.comp (commutator M).subtype).range = commutator B := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, map_commutator_eq,
      MonoidHom.range_eq_top.mpr hr, commutator_def]
  have hc := central_on_derived π α cπ (comap_central β cβ L)
  have hM := restrict (r.comp (commutator M).subtype) hc f hf (hd.trans_eq he.symm)
  exact ((hM.map _ (commutator M).subtype_injective).map _ M.subtype_injective).map _
    J.subtype_injective

end MagicWord.CentralCover
