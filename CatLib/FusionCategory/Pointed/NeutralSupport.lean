/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:50:00 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DoubleCosetStabilizer
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.TensorCategory.Module.RegularTwist
public import CatLib.TensorCategory.Module.StabilizerEmbedding

/-! # The neutral double coset and the regular right module -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra MonObj
open DoubleCosetSupport MonoidalLeftAction
open scoped Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H
local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => Bimodule.right (Bimod.regular (algebra H (Set.toFinite _) ψ hψ hω))
local notation "j" => basisInclusion (k := k) H (Set.toFinite _)

theorem lineAction_equivalence (a : H) : (actionLeft M (L a.val)).IsEquivalence :=
  (isTensorInvertible_of_groupFamily (TwistedGradedVec.homogeneousLine ω hω)
    (TwistedGradedVec.lineUnitIso ω hω) (GradedVec.lineTensorIso k) a.val).isEquivalence_actionLeft M

/-- The summands act on the regular right module by left multiplication. -/
def regularStabilizer : ModuleFunctor.Stabilizer (C := T) H R := by
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let (a : H) : (actionLeft M (L a.val)).IsEquivalence := lineAction_equivalence a
  refine ModuleFunctor.Stabilizer.ofAlgebra (A := (Alg).X) (fun a => L a.val)
    (fun a => j a) (basis_mul H hω ψ hψ) ?_ (fun a => inferInstance)
  intro a
  let : Simple (L a.val ⊙ₗ R) := simple_obj (actionLeft M (L a.val)) R
  apply isIso_of_hom_simple
  intro z
  apply basisInclusion_ne_zero (k := k) H (Set.toFinite _) a
  apply Bimodule.regular_action_injective (A := Alg)
  have u := congrArg Monad.Algebra.Hom.f z
  change (j a ⊗ₘ 𝟙 (Alg).X) ≫ μ[(Alg).X] = 0 at u
  rw [tensorHom_id] at u
  rw [MonoidalPreadditive.zero_whiskerRight,zero_comp]
  exact u

variable [IsAlgClosed k] [CharZero k]

/-- The fusion subcategory on the identity double coset. -/
def neutralClasses : ClosedSimpleClasses k D :=
  ClosedSimpleClasses.ofTensorClosed k (fun i => degree i = q 1) degree_unit (by
    intro i b l hi hb nz
    have : Nontrivial (l.rep ⟶ i.rep ⊗ b.rep) :=
      Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (show Module.finrank k _ ≠ 0 from nz))
    obtain ⟨f,hf⟩ := exists_ne (0 : l.rep ⟶ i.rep ⊗ b.rep)
    obtain ⟨g,e⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract hf
    obtain ⟨z,hz⟩ := exists_degree l.rep
    obtain ⟨x,y,hx,hy,rfl⟩ := hasDegree_tensor_iff.mp (hz.of_retract
      (show Retract l.rep (i.rep ⊗ b.rep) from ⟨f,g,e⟩))
    exact ((degree_iff l _).mpr hz).trans (unit_iff.mpr (H.mul_mem
      (unit_iff.mp (((degree_iff i x).mpr hx).symm.trans hi))
      (unit_iff.mp (((degree_iff b y).mpr hy).symm.trans hb)))))

local notation "N" => neutralClasses (hω := hω) (hψ := hψ)
local notation "S" => regularStabilizer (hω := hω) (hψ := hψ)

theorem neutral_support (P : (N).Category) (x : G) (hx : HasDegree P.obj x) : x ∈ H := by
  obtain ⟨i,d,h⟩ := hx.constituent
  exact unit_iff.mp (((degree_iff i x).mpr d).symm.trans (P.property i h))

theorem neutral_copies (P : (N).Category) : Semisimple.Copies R (Bimodule.right P.obj) := by
  apply Semisimple.Copies.of_support ((semisimple_indecomposable hω H ψ hψ).1 _)
  intro Y _ i hi
  obtain ⟨p,e⟩ := ((semisimple_indecomposable hω H ψ hψ).1 _).simple_map_retract hi
  have hit : ∃ x : G, Nontrivial (Y.A.obj.obj ⟨x⟩) := by
    by_contra! miss
    apply id_nonzero Y
    apply Monad.Algebra.Hom.ext
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    apply NatTrans.ext
    funext ⟨g⟩
    apply ModuleCat.hom_ext
    ext v
    exact (miss g).elim _ _
  obtain ⟨x,hx⟩ := hit
  let r : Retract Y (Bimodule.right P.obj) := ⟨i,p,e⟩
  have h : x ∈ H := neutral_support P x
    (degree_of_retract (r.map (rightModuleMonad (Alg).X).forget) hx)
  let U := freeAt (hω := hω) (hψ := hψ) x
  let : Simple U := freeAt_simple x
  let : Nontrivial (U ⟶ Y) :=
    (TwistedGradedVec.freeLineHomEquiv ω hω (Alg).X x Y).nontrivial_congr.mpr hx
  obtain ⟨f,nz⟩ := exists_ne (0 : U ⟶ Y)
  let := isIso_of_hom_simple nz
  exact ⟨(asIso f).symm ≪≫ (S).e ⟨x,h⟩⟩

end CatLib.GroupTheoreticalCategory
