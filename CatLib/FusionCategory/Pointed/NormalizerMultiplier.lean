/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:58:48 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NormalizerAction
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Morita.ActionAlgebra
public import CatLib.Models.GradedVec.Twist.SubgroupCharacters

/-! # The stabilizer obstruction for a normalizer coset

Use the internal end of the translated regular module to define the
multiplier without a choice of normalizations for the associator.
-/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open TwistedGradedVec MonoidalLeftAction Subgroup ModuleInternalHom
open scoped MonoidalLeftAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H

variable [IsAlgClosed k] [CharZero k]
local notation "N" => normalizer (H : Set G)
local notation "π" => QuotientGroup.mk' (H.subgroupOf (normalizer H))
local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => RightModules.regular (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))

omit [IsAlgClosed k] [CharZero k] in
theorem translated_stabilizer (x : N) :
    letI := simpleAction ω hω M
    letI : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
    MulAction.stabilizer G (x.val • SimpleClass.of R) = H := by
  let := simpleAction ω hω M
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let i := SimpleClass.of R
  have e : MulAction.stabilizer G i = H := stabilizer_regular hω H ψ hψ
  ext g
  have h : x.val⁻¹*g*x.val ∈ H ↔ g ∈ H := (mem_normalizer_iff''.mp x.property g).symm
  rw [← h, MulAction.mem_stabilizer_iff]
  have t : x.val⁻¹*g*x.val ∈ H ↔ (x.val⁻¹*g*x.val) • i = i :=
    (congrArg (fun S : Subgroup G => x.val⁻¹*g*x.val ∈ S) e.symm).to_iff.trans MulAction.mem_stabilizer_iff
  rw [t]
  change g • (x.val • i) = x.val • i ↔ _
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

/-- The cochain of the endomorphism algebra of the free right line differs
from ψ by a coboundary exactly on the image of the invertible classes. -/
theorem exists_translated_multiplier (x : N) :
    ∃ (i : SimpleClass M) (_ : i.rep ≅ (rightModuleMonad (Alg).X).free.obj (L x.val))
      (e : ModuleInternalHom T i.rep i.rep (Alg).X) (φ : H → H → kˣ)
      (hφ : IsSubgroupAlgebraCochain ω H φ),
      endAlgebra e = algebra H (Set.toFinite _) φ hφ hω ∧
      (π x ∈ (normalizerHom (hω := hω) (hψ := hψ)).range ↔
        ∃ s : H → kˣ, ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b) := by
  let := simpleAction ω hω M
  let : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ
  let i := x.val • SimpleClass.of R
  let f : i.rep ≅ (rightModuleMonad (Alg).X).free.obj (L x.val) :=
    simpleActionRep ω hω M x.val (SimpleClass.of R) ≪≫
      (actionLeft M (L x.val)).mapIso (SimpleClass.repOfIso R)
  let : LinearModuleCategory T M k := RightModules.linearModuleCategory k (Alg).X
  let r := fusionWitness (C := T) k i.rep i.rep
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  have hs : MulAction.stabilizer G i = H :=
    translated_stabilizer (hω := hω) (hψ := hψ) x
  let j : (endAlgebra r).X ≅ (Alg).X := internalEndIsoStabilizer i r ≪≫
    eqToIso (congrArg (fun S : Subgroup G =>
      (show T from GradedVec.supportedLines k S (Set.toFinite _))) hs)
  let e := r.ofIsoObj j.symm
  obtain ⟨φ,hφ,hm⟩ := exists_cochain_of_algebra H (Set.toFinite _) hω (endAlgebra e).mon
    (end_coefficient_ne_zero ω hω i H _ e)
  have he : endAlgebra e = algebra H (Set.toFinite _) φ hφ hω :=
    congrArg (fun m : MonObj (Alg).X => @Mon.mk _ _ _ (Alg).X m) hm
  refine ⟨i,f,e,φ,hφ,he,?_⟩
  rw [normalizerHom_range_iff, ← iso_iff_rescaling H (Set.toFinite _) hω ψ φ hψ hφ, ← he]
  let : IsMonHom (Iso.refl (Alg).X).hom := inferInstanceAs (IsMonHom (𝟙 (Alg).X))
  constructor
  · rintro ⟨a⟩
    let := ModObj.ofIso (Iso.refl (Alg).X) f.symm
    have conn : Module.finrank k (𝟙_ T ⟶ (Alg).X) = 1 :=
      (RightModules.regularEndLinearEquiv k (Alg).X).finrank_eq.symm.trans
        (finrank_endomorphism_simple_eq_one k R)
    exact MixedGram.internal_end_iso_of_action k (Alg) (separable hω H ψ hψ) conn e (Iso.refl _)
  · rintro ⟨a⟩
    let := MixedGram.homActionEquiv (Alg) e a.hom
    exact ⟨ModObj.ofIso (Iso.refl (Alg).X) f⟩

end CatLib.GroupTheoreticalCategory
