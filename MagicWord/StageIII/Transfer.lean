import MagicWord.StageIII.Central

/-!
# The product of the four conjugates

The transfer is multiplicative on central values of words in the first pair.
This lets us multiply the conjugates *before* collecting the relators into
powers, avoiding any choice of a normal form for an element of a normal closure.
-/

namespace MagicWord.StageIII
variable {G : Type} [Group G] {a b q e u v : G}

def half (q z : G) : G := rot q (rot q z) * z
def transfer (q z : G) : G := rot q (half q z) * half q z

theorem transfer_one (q : G) : transfer q 1 = 1 := by simp [transfer, half]

/-- A central value of a free word. -/
structure Good (a q z : G) : Prop where
  cent : Cent a q z
  word : ∃ r, value a q r = z

theorem Good.inv (h : Good a q u) : Good a q u⁻¹ := by
  obtain ⟨r, hr⟩ := h.word
  exact ⟨h.cent.inv, r⁻¹, by rw [map_inv, hr]⟩

theorem Good.mul (hu : Good a q u) (hv : Good a q v) : Good a q (u * v) := by
  obtain ⟨r, hr⟩ := hu.word
  obtain ⟨s, hs⟩ := hv.word
  exact ⟨hu.cent.mul hv.cent, r * s, by rw [map_mul, hr, hs]⟩

theorem Good.pow (hu : Good a q u) (n : ℕ) : Good a q (u ^ n) := by
  obtain ⟨r, hr⟩ := hu.word
  exact ⟨hu.cent.pow n, r ^ n, by rw [map_pow, hr]⟩

namespace Pairs
variable (h : Pairs a b q e)
include h

theorem good_opp (hu : Good a q u) : Good a q (rot q (rot q u)) := by
  obtain ⟨r, hr⟩ := hu.word
  exact ⟨h.cent_opposite hu.cent, theta r, by rw [← h.swap, hr]⟩

theorem transfer_mul (hu : Good a q u) (hv : Good a q v) :
    transfer q (u * v) = transfer q u * transfer q v := by
  obtain ⟨r, hr⟩ := (h.good_opp hv).word
  have hc : Commute u (rot q (rot q v)) := hr ▸ hu.cent r
  have hh : half q (u * v) = half q u * half q v := by
    rw [half, map_mul, map_mul, hc.symm.mul_mul_mul_comm, half, half]
  obtain ⟨s, hs⟩ := ((h.good_opp hv).mul hv).word
  obtain ⟨t, ht⟩ := ((h.good_opp hu).mul hu).word
  have hd : Commute (rot q (half q v)) (half q u) := by
    rw [half, half, ← hs, ← ht]
    exact h.cent_rot s t
  rw [transfer, hh, map_mul, hd.mul_mul_mul_comm, transfer, transfer]

theorem transfer_inv (hu : Good a q u) : transfer q u⁻¹ = (transfer q u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.transfer_mul hu.inv hu, inv_mul_cancel, transfer_one]

theorem transfer_pow (hu : Good a q u) (n : ℕ) :
    transfer q (u ^ n) = transfer q u ^ n := by
  induction n with
  | zero => simp [transfer_one]
  | succ n ih => rw [pow_succ, h.transfer_mul (hu.pow n) hu, ih, pow_succ]

theorem transfer_theta (r : F Two) : transfer q (value a q (theta r * r⁻¹)) = 1 := by
  have hh : half q (value a q (theta r * r⁻¹)) = 1 := by
    rw [half, h.swap]
    simp only [map_mul, map_inv, value, ev_theta]
    group
  rw [transfer, hh, map_one, one_mul]

end Pairs

variable {U W : F Two} (h : Pairs a b q (E a q U W))
include h

/-- Lemma 6.6, final identity.  Multiplying in descending order makes the
four intermediate factors telescope. -/
theorem Pairs.transfer_word : transfer q (value a q W) = E a q U W ^ 4 := by
  let u := value a q U
  let w := value a q W
  let s := E a q U W
  have hu : rot q (rot q (rot q (rot q u))) = u := h.cycle U
  have hs : rot q s = s := h.fixed
  have hsu : Commute s u := (Commute.refl u).mul_left (h.cent_rot (U⁻¹ * W) U)
  have hsu' : Commute s (rot q u) := by simpa only [hs] using rotate q hsu
  have hsu'' : Commute s (rot q (rot q u)) := by simpa only [hs] using rotate q hsu'
  have hsu''' : Commute s (rot q (rot q (rot q u))) := by
    simpa only [hs] using rotate q hsu''
  have hw : w = u * (rot q (rot q (rot q u)))⁻¹ * s := by
    have hh := h.split_back
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc] at hh
    exact hh
  have hw₁ := congrArg (rot q) hw
  simp only [map_mul, map_inv, hu, hs] at hw₁
  have hw₂ := congrArg (rot q) hw₁
  simp only [map_mul, map_inv, hs] at hw₂
  have hw₃ := congrArg (rot q) hw₂
  simp only [map_mul, map_inv, hs] at hw₃
  have hc := h.cent_rot W (theta W)
  rw [← h.swap] at hc
  change transfer q w = s ^ 4
  rw [transfer, half, map_mul, hc.mul_mul_mul_comm, hw₃, hw₂, hw₁, hw]
  have hx (i j k : G) (hj : Commute s j) (hk : Commute s k) :
      i * j⁻¹ * s * (j * k⁻¹ * s) = i * k⁻¹ * s ^ 2 := by
    rw [mul_assoc (i * j⁻¹), ← mul_assoc s, (hj.mul_right hk.inv_right).eq]
    rw [pow_two]
    group
  rw [hx _ _ _ hsu'' hsu', hx _ _ _ hsu hsu''', mul_assoc (_ * _),
    ← mul_assoc (s ^ 2), ((hsu'.mul_right hsu'''.inv_right).pow_left 2).eq]
  group

end MagicWord.StageIII
