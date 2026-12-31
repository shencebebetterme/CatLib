/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:38:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitDenominators
public import CatLib.FusionCategory.Frobenius.AffineNormalization
public import CatLib.FusionCategory.Frobenius.SubcoverTests

/-! # Conjugacy of valuation rings under a compact group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

open scoped Pointwise
variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
    {S : Set N}

omit [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem unit_lift (h : available ρ U S) (w : available ρ W S)
    (i : S.Infinite) (d : localOrbit ρ) (g : G)
    (e : ∀ z ∈ common ρ U W, W.valuation (ρ g z) < 1 ↔ U.valuation z < 1)
    (hx : x ∈ U) : ρ g x ∈ W := by
  obtain ⟨b,v,r,p⟩ := h.fraction w i d hx
  have l : 1 ≤ W.valuation (ρ g b) := le_of_not_gt (fun t => r.not_lt ((e b v).mp t))
  have a : W.valuation (ρ g (x*b)) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (bounded_iff.mp p.2 g)
  rw [map_mul,map_mul] at a
  exact (W.valuation_le_one_iff _).mp ((le_mul_of_one_le_right' l).trans a)

theorem conjugate_rings (h : available ρ U S) (w : available ρ W S)
    (i : S.Infinite) (d : localOrbit ρ)
    (agree : ∀ z ∈ invariants ρ, U.valuation z < 1 ↔ W.valuation z < 1) :
    ∃ g, ∀ z, ρ g z ∈ W ↔ z ∈ U := by
  let Z := common ρ U W
  let st : Stable ρ Z := common_stable
  let _ := MulSemiringAction.compHom Z st.action
  let _ : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  let A : Z →+* U := Subring.inclusion (inf_le_left.trans bounded_le)
  let B : Z →+* W := Subring.inclusion (inf_le_right.trans bounded_le)
  have c (z : Z) : IsLocallyConstant fun g : G => g • z := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (d z.val) g] with a e
    exact Subtype.ext e
  have : ContinuousSMul G Z :=
    ⟨continuous_prod_of_discrete_right.mpr fun z => (c z).continuous⟩
  let T := FixedPoints.subring Z G
  have : Algebra.IsInvariant T Z G := ⟨fun x hx => ⟨⟨x,hx⟩,rfl⟩⟩
  let F := RingHom.ker ((residue U).comp A)
  let J := RingHom.ker ((residue W).comp B)
  have f (z : Z) : z ∈ F ↔ U.valuation z.val < 1 :=
    (residue_eq_zero_iff _).trans (U.valuation_lt_one_iff _)
  have j (z : Z) : z ∈ J ↔ W.valuation z.val < 1 :=
    (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  have : F.IsPrime := RingHom.ker_isPrime _
  have : J.IsPrime := RingHom.ker_isPrime _
  have under : F.under T = J.under T := by
    ext z
    exact (f z.val).trans ((agree _ (fun g => congrArg Subtype.val (z.2 g))).trans (j z.val).symm)
  obtain ⟨g,e⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := G) F J under
  have left (z) (hz : z ∈ Z) : W.valuation (ρ g z) < 1 ↔ U.valuation z < 1 := by
    let a : Z := ⟨z,hz⟩
    refine (j (g • a)).symm.trans (Iff.trans ?_ (f a))
    rw [e,Ideal.smul_mem_pointwise_smul_iff]
  refine ⟨g,fun z => ⟨fun m => ?_,unit_lift h w i d g left⟩⟩
  have right (b) (v : b ∈ common ρ W U) :
      U.valuation (ρ g⁻¹ b) < 1 ↔ W.valuation b < 1 := by
    have u := left _ (st g⁻¹ b ⟨v.2,v.1⟩)
    rw [← RingAut.mul_apply,← map_mul,mul_inv_cancel,map_one,RingAut.one_apply] at u
    exact u.symm
  have u := unit_lift w h i d g⁻¹ right m
  rwa [← RingAut.mul_apply,← map_mul,inv_mul_cancel,map_one,RingAut.one_apply] at u

variable {E L : Type} [Field E] [Field L]

theorem comap_unit (f : E →+* N) (a : E) :
    (W.comap f).valuation a = 1 ↔ W.valuation (f a) = 1 := by
  rw [le_antisymm_iff,le_antisymm_iff (a := W.valuation (f a)),
    (W.comap f).valuation_le_one_iff,W.valuation_le_one_iff]
  exact and_congr Iff.rfl (by simpa only [not_lt] using not_congr (small_preimage (W := W) f a))

def inside (W : ValuationSubring N) (f : E →+* N) : W.comap f →+* W :=
  f.restrict _ _ (fun _ h => h)

theorem placed.comp {a : W →+* L} (h : placed a) (f : E →+* N) :
    placed (a.comp (inside W f)) :=
  fun z => (h _).trans (comap_unit f z.val).symm

theorem placed.residue_map (a : W →+* L) (h : placed a) :
    ∃ e : ResidueField W →+* L, ∀ z, e (residue W z) = a z := by
  have sub : RingHom.ker (residue W) ≤ RingHom.ker a := by
    intro z hz
    have m := (W.valuation_lt_one_iff z).mp ((residue_eq_zero_iff _).mp hz)
    exact RingHom.mem_ker.mpr (by_contra fun ne => m.ne ((h z).mp ne))
  exact ⟨_,fun z => RingHom.liftOfSurjective_comp_apply _ (residue_surjective) ⟨a,sub⟩ z⟩

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
