import MagicWord.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The four words of Proposition 3.2

We index the words by `Fin 4` starting at zero. Their definitions are polymorphic
in the ambient group. In particular applying `C` to free generators gives the
actual word, and `map_C` computes every substitution.
-/

namespace MagicWord

variable {G H : Type} [Group G] [Group H]

namespace FourWords

/-- The shifts 35, 43, 51 and 59. -/
def r (i : Fin 4) : ℕ := 35 + 8 * i.val

/-- The inner word, supported at the single coordinate `r i` in the model. -/
def V (i : Fin 4) (u v : G) : G :=
  let k := br u v
  let l := cj k (u ^ r i)
  br (br k l) l

end FourWords

open FourWords

/-- The words $C_1,\ldots,C_4$ of Section 3, with the product in increasing order. -/
def C (i : Fin 4) (x y : G) : G :=
  ((List.range p).map fun j => cj (V i (x ^ 2) (y ^ 2)) ((x ^ 2) ^ j)).prod

@[simp] theorem map_C (φ : G →* H) (i : Fin 4) (x y : G) :
    φ (C i x y) = C i (φ x) (φ y) := by
  simp only [C, V, map_list_prod, List.map_map, Function.comp_def, br, cj, map_mul,
    map_inv, map_pow]

namespace FourWords

private theorem br_mem {K : Subgroup G} {u v : G} (hu : u ∈ K) (hv : v ∈ K) :
    br u v ∈ ⁅K, K⁆ := by
  simpa only [commutatorElement_def, inv_inv, br] using
    Subgroup.commutator_mem_commutator (K.inv_mem hu) (K.inv_mem hv)

private theorem V_mem {K : Subgroup G} (i : Fin 4) {u v : G} (hu : u ∈ K) (hv : v ∈ K) :
    V i u v ∈ ⁅⁅K, K⁆, ⁅K, K⁆⁆ := by
  have hk := br_mem hu hv
  have hl : cj (br u v) (u ^ r i) ∈ ⁅K, K⁆ := by
    have hpow := K.pow_mem hu (r i)
    have h (g : G) (hg : g ∈ K) : cj g (u ^ r i) ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem hpow) hg) hpow
    rw [show cj (br u v) (u ^ r i) =
        br (cj u (u ^ r i)) (cj v (u ^ r i)) by unfold br cj; group]
    exact br_mem (h u hu) (h v hv)
  let L : Subgroup G := ⁅K, K⁆
  have hk' : br (br u v) (cj (br u v) (u ^ r i)) ∈ L :=
    L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem hk) (L.inv_mem hl)) hk) hl
  exact br_mem hk' hl

end FourWords

/-- Every word lies in the second derived subgroup of the subgroup of squares. -/
theorem C_mem (i : Fin 4) (x y : G) :
    C i x y ∈ ⁅⁅Subgroup.closure {x^2, y^2}, Subgroup.closure {x^2, y^2}⁆,
      ⁅Subgroup.closure {x^2, y^2}, Subgroup.closure {x^2, y^2}⁆⁆ := by
  let K : Subgroup G := Subgroup.closure {x^2, y^2}
  have hx : x ^ 2 ∈ K := Subgroup.subset_closure (by simp)
  have hy : y ^ 2 ∈ K := Subgroup.subset_closure (by simp)
  apply Subgroup.list_prod_mem
  intro w hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  let φ := MulAut.conj (((x^2)^j)⁻¹)
  have h {g : G} (hg : g ∈ K) : φ g ∈ K := K.mul_mem
    (K.mul_mem (K.inv_mem (K.pow_mem hx j)) hg) (K.inv_mem (K.inv_mem (K.pow_mem hx j)))
  have eq : φ (V i (x^2) (y^2)) = V i (φ (x^2)) (φ (y^2)) := by
    simp only [V, br, cj, map_mul, map_inv, map_pow]
  have hv := V_mem i (h hx) (h hy)
  rw [← eq] at hv
  simpa only [φ, MulAut.conj_apply, inv_inv, cj] using hv

theorem C_mem_commutator (i : Fin 4) (x y : G) : C i x y ∈ commutator G :=
  Subgroup.commutator_mono le_top le_top (C_mem i x y)

end MagicWord
