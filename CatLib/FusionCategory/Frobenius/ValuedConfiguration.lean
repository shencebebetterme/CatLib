/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:23:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedQuotient
public import CatLib.FusionCategory.Frobenius.SpecializedPoints
public import CatLib.FusionCategory.Frobenius.BoundedChart

/-! # Locating the center of a curve on a ratio chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial
variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l : Type} [Field l] [Finite l]
    [Algebra (AlgebraicClosure l) K]

local notation "𝕜" => AlgebraicClosure l
open Filter Topology

variable {P : NormalExtension (Base w l)} {A : Constants P l}
    {M : Frame A K} {Y : RootFrame P}

namespace Frame

variable (M Y) [ExpChar K p] (d : PureExtension M.j p)
open IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z : Fin n → N}
    {φ : G →* RingAut N} {Δ : Subgroup G}
variable (b : SpecialFiber V W (AlgebraicClosure l) (M.x Y) (colorPerm w) Δ φ z) [Finite G]
variable {M Y} {u : P.S →+* E} (r : LocalPoint M.j u p) (U : ValuationSubring E)
    {a : Form n → Nˣ} {m : ℕ}

omit [ExpChar K p] [Finite G] in
theorem scalar_mem (c : V) : scalar V N c ∈ centerRing r b.ψ U := by
  let v := b.e (residue V c)
  have h : b.ψ (b.gauss.above.i c) = M.j (A.i v) :=
    (b.coeff c).trans (M.constant v).symm
  obtain ⟨mem,e⟩ := r.regular b.ψ (b.gauss.above.mem c) h
  apply (mem_center _ _ _).mpr
  refine ⟨mem,?_⟩
  rw [e,← U.valuation_le_one_iff]
  by_cases z : v = 0
  · simp [z]
  exact (Constants.value_of_constant (u.comp A.i) U v z).le

omit [ExpChar K p] [Finite G] in
theorem coordinate_mem (i) : z i ∈ (r.evaluate b.ψ).dom :=
  (r.regular b.ψ (b.gauss.vars i) (s := Y.root i) (b.variable_eq i)).1

omit [ExpChar K p] [Finite G] in
theorem form_value (c) :
    ∃ t : form z c ∈ W, b.ψ ⟨_,t⟩ = M.j (form Y.root c) := by
  let v (i) : W := ⟨_,b.gauss.vars i⟩
  have eq : W.subtype (form v c) = form z c := form_map W.subtype v c
  refine ⟨eq ▸ (form v c).2,?_⟩
  have t : (⟨form z c,eq ▸ (form v c).2⟩ : W) = form v c := Subtype.ext eq.symm
  rw [t,form_map,form_map]
  exact congrArg (fun q => form q c) (funext b.variable_eq)

omit [ExpChar K p] [Finite G] in
theorem inverse_form (hn : (n : ResidueField V) ≠ 0) {c}
    (nz : u (form Y.root c) ≠ 0) : (form z c)⁻¹ ∈ (r.evaluate b.ψ).dom := by
  obtain ⟨t,e⟩ := form_value b c
  apply r.unit b.ψ t _ e nz
  rw [← W.valuation_le_one_iff,map_inv₀,form_unit b.gauss hn,inv_one]

omit [ExpChar K p] [Finite G] in
theorem center_chart (hn : (n : ResidueField V) ≠ 0)
    (nz : u (algebraMap _ _ (divisor w l)) ≠ 0) (val : ∀ c, (a c).val = form z c) :
    ∃ i, baseRing (scalar V N) (weight a) i ≤ centerRing r b.ψ U := by
  let v (c) := u (form Y.root c)
  obtain ⟨i,_,small,_⟩ := ordered_choice fun c => U.valuation (v c)
  have zero (c) (h : v c = 0) : c = some none := by
    unfold v at h
    rw [form_map] at h
    rcases c with _|(_|e)
    · exact (one_ne_zero h).elim
    · rfl
    exact (e.2 (Y.distinct_at u nz (sub_eq_zero.mp h))).elim
  have record (c) : form z c ∈ (r.evaluate b.ψ).dom ∧ (r.evaluate b.ψ).val (form z c) = v c := by
    obtain ⟨t,q⟩ := form_value b c
    exact r.regular _ t q
  refine ⟨i,generates a _ (scalar_mem b r U) ?_⟩
  intro s c hc
  have l := small s c hc
  by_cases e : v c = 0
  · have r' := le_antisymm (show U.valuation (v (i s).val) ≤ 0 by
      simpa only [e,map_zero] using l) zero_le
    have eq : (i s).val = c :=
      (zero _ (U.valuation.zero_iff.mp r')).trans (zero _ e).symm
    rw [eq,div_self',Units.val_one]
    exact Subring.one_mem _
  have inv := inverse_form b r hn e
  rw [Units.val_div_eq_div_val,val,val,div_eq_mul_inv,mem_center]
  refine ⟨(r.evaluate b.ψ).dom.mul_mem (record _).1 inv,?_⟩
  rw [Axis.PartialMap.mul _ (record _).1 inv,Axis.PartialMap.inv _ (record _).1 inv,
    (record _).2,(record _).2,← U.valuation_le_one_iff,← div_eq_mul_inv,map_div₀,
    div_le_iff₀ (U.valuation.pos_iff.mpr e),one_mul]
  exact l

end Frame

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
