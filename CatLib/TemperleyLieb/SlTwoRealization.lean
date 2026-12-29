/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The comparison by multiplicities follows quantum-topology 4934c65,
Lemmas/TemperleyLieb/VerlindeCorrespondence and Lemmas/Semisimple/TensorDecomposition.
-/
module

public import CatLib.TemperleyLieb.SlTwo
public import CatLib.Models.GradedVec.LineDecomposition
public import CatLib.Models.SlTwo.SU2
public import CatLib.CategoryTheory.Semisimple.SchurTensor

/-! # Jones–Wenzl objects in the graded model of sl₂

The multiplicity functor identifies Jones–Wenzl objects with homogeneous
lines. The fusion rules give a comparison on pairs of generators, which
extends naturally to all summands. Compatibility with the associators
is a separate condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TemperleyLieb
open CategoryTheory MonoidalCategory SlTwo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (k : ℕ)

local notation "δ" => loopValue k
local notation "C" => CategoryTheory.Quotient (karoubiNegligibleRel ℂ δ)
local notation "Q" => Quotient.functor (karoubiNegligibleRel ℂ δ)
local notation "P" a:max => jwKaroubi ℂ δ a

/-- The Schur generators of the semisimple quotient indexed by the sl₂ alcove. -/
def jwGenerators : SchurGenerators ℂ (Weight k) C where
  obj i := (Q).obj (P i.val)
  scalars i := by
    obtain ⟨_,s,n,_⟩ := karoubiQuotient_schur ℂ δ (k+1) (loop_values k).1 (loop_values k).2
    let : Nontrivial (End ((Q).obj (P i.val))) := ⟨1,0,fun h => n i (congrArg End.asHom h)⟩
    refine ⟨(algebraMap ℂ _).injective,?_⟩
    intro f
    obtain ⟨a,ha⟩ := s i f.asHom
    exact ⟨a,End.ext ha.symm⟩
  orthogonal h f :=
    (karoubiQuotient_schur ℂ δ (k+1) (loop_values k).1 (loop_values k).2).1.eq_zero h f
  generate X := by
    obtain ⟨d⟩ := (karoubiQuotient_schur ℂ δ (k+1) (loop_values k).1 (loop_values k).2).2.2.2 X
    exact ⟨_,d.idx,d.π,d.ι,d.total⟩

/-- A fully faithful linear realization in the graded spaces of the sl₂ model. -/
abbrev slTwoFunctor : C ⥤ GradedVec ℂ (Weight k) := (jwGenerators k).multiplicities

def slTwoFullyFaithful : (slTwoFunctor k).FullyFaithful := (jwGenerators k).fullyFaithful

def lineIso (a : Weight k) :
    (slTwoFunctor k).obj ((Q).obj (P a.val)) ≅ GradedVec.line ℂ a :=
  (jwGenerators k).generatorIso a

theorem tensor_finrank (hk : 1 ≤ k) (a b c : Weight k) :
    Module.finrank ℂ (((slTwoFunctor k).obj ((Q).obj
      (karoubiTensor (P a.val) (P b.val)))).obj.obj ⟨c⟩) = fusion k a b c := by
  let Z := (Q).obj (karoubiTensor (P a.val) (P b.val))
  have m := (su2_level_k_fusion_rules k hk δ (by unfold loopValue;push_cast;rfl)).2.2.2.2
    a b (by omega) (by omega)
  have : Module.Finite ℂ ((jwGenerators k).obj c ⟶ Z) := (jwGenerators k).hom_finite _ _
  change Module.finrank ℂ ((jwGenerators k).obj c ⟶ Z) = _
  apply Nat.cast_injective (R := Cardinal)
  rw [Module.finrank_eq_rank]
  exact m.2 c (by omega)

theorem tensorLines (hk : 1 ≤ k) (a b : Weight k) :
    Nonempty ((slTwoFunctor k).obj ((Q).obj (karoubiTensor (P a.val) (P b.val))) ≅
      (channels k).tensor (GradedVec.line ℂ a) (GradedVec.line ℂ b)) := by
  refine ⟨GradedVec.isoOfFiberFinrankEq _ _ fun c => (tensor_finrank k hk a b c).trans ?_⟩
  let T := (channels k).tensor (GradedVec.line ℂ a) (GradedVec.line ℂ b)
  refine Eq.trans ?_ (lineHomEquivFiber c T).finrank_eq
  have h := lineTensor_multiplicity (k := ℂ) (channels k) a b c
  simp only [allows_iff] at h
  exact (fusion_eq_ite k a b c).trans h.symm

/-- Multiplicities regarded as an object of the recoupled category. -/
abbrev toSU2 (ℓ : ℕ) :
    CategoryTheory.Quotient (karoubiNegligibleRel ℂ (loopValue ℓ)) ⥤ SU2 ℓ := slTwoFunctor ℓ

/-- Extend the fusion-rule comparison on pairs of Jones–Wenzl objects
naturally in both arguments. -/
def su2TensorIso (ℓ : ℕ) (pos : 0 < ℓ) :
    curriedTensorPre (toSU2 ℓ) ≅ curriedTensorPost (toSU2 ℓ) := by
  letI : (toSU2 ℓ).Additive := inferInstanceAs (slTwoFunctor ℓ).Additive
  letI : (toSU2 ℓ).Linear ℂ := inferInstanceAs ((slTwoFunctor ℓ).Linear ℂ)
  exact (jwGenerators ℓ).tensorComparison (toSU2 ℓ) fun a b =>
    tensorIso (lineIso ℓ a) (lineIso ℓ b) ≪≫ (tensorLines ℓ pos a b).some.symm

/-- Evaluate the natural comparison on arbitrary summands. -/
theorem slTwoFunctor_channels (hk : 1 ≤ k)
    (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := slTwoFunctor k
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      (channels k).tensor (F.obj ((Q).obj U)) (F.obj ((Q).obj V))) :=
  ⟨(((su2TensorIso k hk).app ((Q).obj U)).app ((Q).obj V)).symm⟩

/-- A fully faithful additive linear realization into the modular category SU(2)ₖ.
The tensor isomorphisms come from the natural comparison `su2TensorIso`. -/
theorem exists_su2_realization (hk : 1 ≤ k) :
    ∃ (F : C ⥤ SU2 k) (_ : F.Additive), F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ a : Weight k, Nonempty (F.obj ((Q).obj (P a.val)) ≅ SU2.line k a)) ∧
      ∀ U V : Idempotents.Karoubi (TLCat ℂ δ),
        Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
          F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  ⟨slTwoFunctor k, inferInstanceAs (slTwoFunctor k).Additive,
    inferInstanceAs ((slTwoFunctor k).Linear ℂ), (slTwoFullyFaithful k).full,
    (slTwoFullyFaithful k).faithful, fun a => ⟨lineIso k a⟩, slTwoFunctor_channels k hk⟩

end CatLib.TemperleyLieb
