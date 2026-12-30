/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:56:29 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NormalizerMultiplier
public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import CatLib.TwoCategory.ChangeAlgebra

/-! # Twisted conjugacy of subgroup parameters for pointed module categories -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra
open MonoidalLeftAction Subgroup ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω}
local notation "T" => TwistedGradedVec ω hω
local notation "L" => homogeneousLine ω hω

/-- A subgroup with a choice of trivialization of the restricted associator. -/
structure SubgroupDatum (h : IsAssociatorCocycle ω) where
  H : Subgroup G
  ψ : H → H → kˣ
  law : IsSubgroupAlgebraCochain ω H ψ

namespace SubgroupDatum
variable (P Q : SubgroupDatum hω)
abbrev alg : Mon T := algebra P.H (Set.toFinite _) P.ψ P.law hω
local notation "A" => P.alg
local notation "B" => Q.alg
local notation "R" => RightModules.regular (Mon.X P.alg)
local notation "S" => RightModules.regular (Mon.X Q.alg)
local notation "M" => RightModules (Mon.X P.alg)
local notation "N" => RightModules (Mon.X Q.alg)

/-- The module structure on the category of right modules for subgroup data. -/
theorem linearModule : LinearModuleCategory (TwistedGradedVec ω hω) (RightModules P.alg.X) k :=
  RightModules.linearModuleCategory k P.alg.X

theorem regular_simple : Simple R := simple_regular P.H _ P.ψ hω P.law

/-- Translation by x must match the stabilizers and permit the left
subgroup action on the translated right regular module. -/
def Matches (x : G) : Prop :=
  P.H = Q.H.map (MulAut.conj x).toMonoidHom ∧
    Nonempty (ModObj (A).X ((rightModuleMonad (B).X).free.obj (L x)))

def Conjugate : Prop := ∃ x, P.Matches Q x

theorem conjugate_of_equivalence (F : ModuleEquivalence T M N) : P.Conjugate Q := by
  let := simpleAction ω hω M
  let := simpleAction ω hω N
  let := P.regular_simple
  let := Q.regular_simple
  let i := SimpleClass.of R
  let j := SimpleClass.of S
  let f := SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence
  have eqv (g : G) : f (g • i) = g • f i :=
    F.groupFamily_map_smul L (lineUnitIso ω hω) (GradedVec.lineTensorIso k) g i
  have stab : MulAction.stabilizer G (f i) = P.H := by
    rw [← stabilizer_regular hω P.H P.ψ P.law]
    ext g
    rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← eqv, f.injective.eq_iff]
  let : Simple (F.toFunctor.obj R) := simple_obj F.toFunctor R
  obtain ⟨x,⟨e⟩⟩ := exists_freeLine_iso ω hω (B).X (F.toFunctor.obj R)
  refine ⟨x,?_,?_⟩
  · let t : (x • j).rep ≅ (rightModuleMonad (B).X).free.obj (L x) :=
      simpleActionRep ω hω N x j ≪≫ (actionLeft N (L x)).mapIso (SimpleClass.repOfIso S)
    have eq : f i = x • j := by
      let a := SimpleClass.mapRepIso F.toFunctor i ≪≫
        F.toFunctor.mapIso (SimpleClass.repOfIso R)
      change SimpleClass.mapEquivalence F.toFunctor i = _
      simpa using SimpleClass.of_eq_iff.mpr ⟨a ≪≫ e.symm ≪≫ t.symm⟩
    have hj : MulAction.stabilizer G j = Q.H := stabilizer_regular hω Q.H Q.ψ Q.law
    rw [← stab,eq,MulAction.stabilizer_smul_eq_stabilizer_map_conj,hj]
  let : ModObj (A).X R := inferInstanceAs (ModObj (A).X (Bimodule.right (Bimod.regular (A))))
  let := ModuleFunctor.mapModObj F.toFunctor (A).X R
  let : IsMonHom (Iso.refl (A).X).hom := inferInstanceAs (IsMonHom (𝟙 (A).X))
  exact ⟨ModObj.ofIso (Iso.refl (A).X) e.symm⟩

variable [IsAlgClosed k] [CharZero k]

/-- Compute the translated cochain from the internal multiplication on the
new basepoint. The remaining obstruction is a coboundary on P.H. -/
theorem translated_cochain (x : G) (hx : P.H = Q.H.map (MulAut.conj x).toMonoidHom) :
    ∃ (i : SimpleClass N) (_ : i.rep ≅ (rightModuleMonad (B).X).free.obj (L x))
      (e : ModuleInternalHom T i.rep i.rep (A).X) (φ : P.H → P.H → kˣ)
      (hφ : IsSubgroupAlgebraCochain ω P.H φ),
      endAlgebra e = algebra P.H (Set.toFinite _) φ hφ hω ∧
      (P.Matches Q x ↔ ∃ s : P.H → kˣ, ∀ a b, P.ψ a b * s (a*b) = s a * s b * φ a b) := by
  let := simpleAction ω hω N
  let := P.regular_simple
  let := Q.regular_simple
  let i := x • SimpleClass.of S
  let f : i.rep ≅ (rightModuleMonad (B).X).free.obj (L x) :=
    simpleActionRep ω hω N x (SimpleClass.of S) ≪≫
      (actionLeft N (L x)).mapIso (SimpleClass.repOfIso S)
  let : LinearModuleCategory T N k := RightModules.linearModuleCategory k (B).X
  let r := fusionWitness (C := T) k i.rep i.rep
  let : (actionRight T i.rep).Additive := Functor.additive_of_preserves_binary_products _
  have hs : MulAction.stabilizer G i = P.H := by
    rw [hx,← stabilizer_regular hω Q.H Q.ψ Q.law]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj x (SimpleClass.of S)
  let j : (endAlgebra r).X ≅ (A).X := internalEndIsoStabilizer i r ≪≫
    eqToIso (congrArg (fun U : Subgroup G =>
      (show T from GradedVec.supportedLines k U (Set.toFinite _))) hs)
  let e := r.ofIsoObj j.symm
  obtain ⟨φ,hφ,hm⟩ := exists_cochain_of_algebra P.H (Set.toFinite _) hω (endAlgebra e).mon
    (end_coefficient_ne_zero ω hω i P.H _ e)
  have he : endAlgebra e = algebra P.H (Set.toFinite _) φ hφ hω :=
    congrArg (fun m : MonObj (A).X => @Mon.mk _ _ _ (A).X m) hm
  refine ⟨i,f,e,φ,hφ,he,?_⟩
  rw [← iso_iff_rescaling P.H (Set.toFinite _) hω P.ψ φ P.law hφ, ← he]
  let : IsMonHom (Iso.refl (A).X).hom := inferInstanceAs (IsMonHom (𝟙 (A).X))
  constructor
  · rintro ⟨_,⟨a⟩⟩
    let := ModObj.ofIso (Iso.refl (A).X) f.symm
    have conn : Module.finrank k (𝟙_ T ⟶ (A).X) = 1 :=
      RightModules.connected_of_simple_regular k (A).X
    exact MixedGram.internal_end_iso_of_action k (A)
      (GroupTheoreticalCategory.separable hω P.H P.ψ P.law) conn e (Iso.refl _)
  · rintro ⟨a⟩
    let := MixedGram.homActionEquiv (A) e a.hom
    exact ⟨hx,⟨ModObj.ofIso (Iso.refl (A).X) f⟩⟩

theorem equivalent_iff : Nonempty (ModuleEquivalence T M N) ↔ P.Conjugate Q := by
  refine ⟨fun ⟨F⟩ => P.conjugate_of_equivalence Q F,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨i,_,e,φ,hφ,he,criterion⟩ := P.translated_cochain Q x h.1
  obtain ⟨a⟩ := (iso_iff_rescaling P.H (Set.toFinite _) hω P.ψ φ P.law hφ).mpr (criterion.mp h)
  let : LinearModuleCategory T N k := RightModules.linearModuleCategory k (B).X
  obtain ⟨ss,irr⟩ := semisimple_indecomposable hω Q.H Q.ψ Q.law
  let E := reconstructionWithEnd ss irr i (fun n => fusionWitness (C := T) k i.rep n) e
  exact ⟨(TwoCategory.rightModulesEquivalence (a ≪≫ eqToIso he.symm)).trans E.inverse⟩

end SubgroupDatum
end CatLib.TwistedGradedVec
