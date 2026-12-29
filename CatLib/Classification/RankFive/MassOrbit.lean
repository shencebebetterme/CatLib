/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:04:56 +08:00
-/
module

public import CatLib.NumberTheory.TraceGap
public import CatLib.NumberTheory.ComplexStabilizer
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Simultaneous Galois action on the two dimension distributions

The orbit of the unit consists of all conjugates of the reciprocal
global Frobenius–Perron dimension. On any complementary part where the
signed weights are rational, the integral weight ratios give a trace
bound. These arguments do not require a bound on rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)


/-- The two mass vectors obtained from the normalized signed dimension
character and the Frobenius–Perron character on the same simple labels. -/
structure MassProfile (ι : Type*) [Fintype ι] where
  unit : ι
  K : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ K
  galois : IsAbelianGalois ℚ K
  π : G →* Equiv.Perm ι
  x : ι → ℝ
  q : ι → ℝ
  xpos : ∀ i, 0 < x i
  qpos : ∀ i, 0 < q i
  xsum : ∑ i, x i = 1
  qsum : ∑ i, q i = 1
  xmem : ∀ i, (x i : ℂ) ∈ K
  qmem : ∀ i, (q i : ℂ) ∈ K
  field_eq : K = IntermediateField.adjoin ℚ {(x unit : ℂ)}
  xmin : ∀ i, i ≠ unit → x unit < x i

  xaction : ∀ (σ : G) i, σ (x i : ℂ) = (x (π σ i) : ℂ)
  qaction : ∀ (σ : G) i, σ (q i : ℂ) = (q (π σ i) : ℂ)
  ratio : ∀ i, IsIntegral ℤ ((x i : ℂ) / q i)
  qmin : ∀ σ, q unit ≤ q (π σ unit)
  amin : ∀ i, x unit / q unit ≤ x i / q i
  mixed : ∀ σ, 1 ≤ ∑ i, q (π σ i) * (x i / q i)

namespace MassProfile
variable {ι : Type*} [Fintype ι] (m : MassProfile ι)

def a (i : ι) : ℝ := m.x i / m.q i

theorem apos (i : ι) : 0 < m.a i := div_pos (m.xpos _) (m.qpos _)

theorem qa (i : ι) : m.q i * m.a i = m.x i := mul_div_cancel₀ _ (m.qpos _).ne'

theorem aint (i : ι) : IsIntegral ℤ (m.a i : ℂ) := by
  rw [a,Complex.ofReal_div]
  exact m.ratio i

theorem aaction (σ : G) (i : ι) : σ (m.a i : ℂ) = (m.a (m.π σ i) : ℂ) := by
  rw [a,a,Complex.ofReal_div,map_div₀,m.xaction,m.qaction,Complex.ofReal_div]

/-- Orbit of the tensor unit under conjugation of signed characters. -/
def orbit : Finset ι :=
  Finset.univ.filter fun i => ∃ σ, m.π σ m.unit = i

theorem in_orbit {i : ι} : i ∈ m.orbit ↔ ∃ σ, m.π σ m.unit = i := by
  simp [orbit]


theorem unit_mem : m.unit ∈ m.orbit :=
  m.in_orbit.mpr ⟨1,by rw [map_one]; rfl⟩

theorem orbit_stable (σ : G) (i : ι) : i ∈ m.orbit ↔ m.π σ i ∈ m.orbit := by
  rw [in_orbit,in_orbit]
  constructor
  · rintro ⟨τ,rfl⟩
    exact ⟨σ * τ,by rw [map_mul];rfl⟩
  · rintro ⟨τ,h⟩
    refine ⟨σ⁻¹ * τ,?_⟩
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,h,← Equiv.Perm.mul_apply,inv_mul_cancel]; rfl

theorem complement_stable (σ : G) (i : ι) : i ∈ m.orbitᶜ ↔ m.π σ i ∈ m.orbitᶜ := by
  rw [Finset.mem_compl,Finset.mem_compl,m.orbit_stable]

/-- The unit conjugates each have multiplicity one among all ordinary weights. -/
theorem x_unique {i j : ι} (hi : i ∈ m.orbit) (eq : m.x i = m.x j) : i = j := by
  obtain ⟨σ,rfl⟩ := m.in_orbit.mp hi
  have g := congrArg (fun r : ℝ => σ⁻¹ (r : ℂ)) eq
  simp [m.xaction,← Equiv.Perm.mul_apply] at g
  have h : (m.π σ)⁻¹ j = m.unit := Classical.byContradiction fun n => (m.xmin _ n).ne g
  rw [← h,← Equiv.Perm.mul_apply,mul_inv_cancel]; rfl


theorem card_orbit : m.orbit.card = Module.finrank ℚ m.K := by
  let := m.finite
  let := m.galois
  let t (σ : G) := m.π σ m.unit
  have eq : (m.orbit : Set ι) = Set.range t := Set.ext fun _ => m.in_orbit
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
  change Nat.card (m.orbit : Set ι) = _
  rw [eq]
  refine card_complex_orbit _ m.field_eq t fun σ τ => ?_
  rw [m.xaction,m.xaction,Complex.ofReal_inj]
  exact ⟨congrArg m.x, m.x_unique (m.in_orbit.mpr ⟨σ,rfl⟩)⟩

theorem π_pow_on_orbit {k : ℕ} (deg : Module.finrank ℚ m.K = k) (σ : G)
    {i : ι} (h : i ∈ m.orbit) : (m.π σ ^ k) i = i := by
  let := m.finite
  let := m.galois
  have a := aut_pow_finrank _ (m.xmem i) σ
  rw [deg,m.xaction,map_pow,Complex.ofReal_inj] at a
  exact (m.x_unique h a.symm).symm


theorem ratio_product {s : Finset ι}
    (stable : ∀ (σ : G) i, i ∈ s ↔ m.π σ i ∈ s) : 1 ≤ ∏ i ∈ s, m.a i := by
  refine (Codegree.product_ge_one m.a (fun i _ => m.aint i)
    (fun i _ => (m.apos i).ne') (fun σ => ⟨m.π σ,stable σ,m.aaction σ⟩)).trans_eq ?_
  exact Finset.prod_congr rfl fun i _ => abs_of_pos (m.apos i)

theorem ratio_sum {s : Finset ι}
    (stable : ∀ (σ : G) i, i ∈ s ↔ m.π σ i ∈ s) :
    ∑ _ ∈ s, (1 : ℝ) ≤ ∑ i ∈ s, m.a i := by
  have a := Real.log_nonneg (m.ratio_product stable)
  rw [Real.log_prod (fun i _ => (m.apos i).ne')] at a
  have b := Finset.sum_le_sum (s := s)
    (fun i _ => Real.log_le_sub_one_of_pos (m.apos i))
  rw [Finset.sum_sub_distrib] at b
  exact sub_nonneg.mp (a.trans b)


/-- On a stable subset where the signed weights are rational,
the ordinary total dominates the signed total. -/
theorem rational_part {s : Finset ι}
    (stable : ∀ (σ : G) i, i ∈ s ↔ m.π σ i ∈ s)
    (fixed : ∀ (σ : G) i, i ∈ s → m.q (m.π σ i) = m.q i) :
    ∑ i ∈ s, m.q i ≤ ∑ i ∈ s, m.x i := by
  have maps (i : ι) (hi : i ∈ s) : m.q i ∈ s.image m.q := Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to maps,← Finset.sum_fiberwise_of_maps_to maps m.x]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  let t := s.filter fun i => m.q i = m.q j
  have inv (σ : G) (i : ι) : i ∈ t ↔ m.π σ i ∈ t := by
    simp only [t,Finset.mem_filter,← stable]
    exact and_congr_right fun hi => by rw [fixed σ i hi]
  have b := mul_le_mul_of_nonneg_left (m.ratio_sum inv) (m.qpos j).le
  rw [Finset.mul_sum,Finset.mul_sum] at b
  refine le_trans (le_of_eq ?_) (b.trans_eq ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_one]
    exact (Finset.mem_filter.mp hi).2
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2,m.qa]


/-- The ordered trace inequality survives cancellation of a rational complement. -/
theorem orbit_inequalities
    (fixed : ∀ (σ : G) i, i ∈ m.orbitᶜ → m.q (m.π σ i) = m.q i) :
    (∑ i ∈ m.orbit, m.q i * m.a i ≤ ∑ i ∈ m.orbit, m.q i) ∧
    ∀ σ, ∑ i ∈ m.orbit, m.q i * m.a i ≤ ∑ i ∈ m.orbit, m.q (m.π σ i) * m.a i := by
  simp_rw [m.qa]
  have h := Finset.sum_compl_add_sum m.orbit m.x
  rw [m.xsum] at h
  constructor
  · have b := Finset.sum_compl_add_sum m.orbit m.q
    rw [m.qsum] at b
    linarith [m.rational_part m.complement_stable fixed]
  intro σ
  have b := m.mixed σ
  rw [← Finset.sum_compl_add_sum m.orbit] at b
  change 1 ≤ (∑ i ∈ m.orbitᶜ, m.q (m.π σ i) * m.a i) + _ at b
  have c : ∑ i ∈ m.orbitᶜ, m.q (m.π σ i) * m.a i = ∑ i ∈ m.orbitᶜ, m.x i :=
    Finset.sum_congr rfl fun i hi => by rw [fixed σ i hi,m.qa]
  rw [c] at b
  exact le_of_add_le_add_left (h.le.trans b)


end MassProfile
/-- Simultaneously renumber both characters by one equivalence. -/
def MassProfile.renumber {k : ℕ} {ι : Type*} [Fintype ι] (p : MassProfile ι)
    (r : Fin k ≃ ι) : G →* Equiv.Perm (Fin k) :=
  r.symm.permCongrHom.toMonoidHom.comp p.π

theorem MassProfile.renumber_apply {k : ℕ} {ι : Type*} [Fintype ι] (p : MassProfile ι)
    (r : Fin k ≃ ι) (σ : G) (i : Fin k) :
    r (p.renumber r σ i) = p.π σ (r i) :=
  r.apply_symm_apply _


namespace MassProfile
variable {ι : Type*} [Fintype ι] (m : MassProfile ι)
    {k : ℕ} (r : Fin k ≃ ι)

include r in
theorem orbit_full (deg : Module.finrank ℚ m.K = k) (i : ι) :
    i ∈ m.orbit := by
  have eq : m.orbit = Finset.univ := Finset.eq_univ_of_card _
    (by rw [m.card_orbit,Fintype.card_congr r.symm,Fintype.card_fin]; exact deg)
  rw [eq]
  exact Finset.mem_univ _

theorem renumber_order (deg : Module.finrank ℚ m.K = k) (σ : G) :
    m.renumber r σ ^ k = 1 := by
  rw [← map_pow]
  apply Equiv.ext
  intro i
  apply r.injective
  rw [renumber_apply,Equiv.Perm.one_apply,map_pow]
  exact m.π_pow_on_orbit deg σ (m.orbit_full r deg _)

end MassProfile
end CatLib.RankFive
