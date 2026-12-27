/-
Copyright 2026 Anthropic PBC. Apache-2.0.
The comparison by multiplicities follows quantum-topology 4934c65,
Lemmas/TemperleyLieb/VerlindeCorrespondence and Lemmas/Semisimple/TensorDecomposition.
-/
module

public import CatLib.TemperleyLieb.SlTwo
public import CatLib.Models.GradedVec.LineDecomposition
public import CatLib.Models.SlTwo.SU2
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Jones–Wenzl objects in the graded model of sl₂

The multiplicity functor identifies Jones–Wenzl objects with homogeneous
lines. Its tensor-product comparison on objects requires only the fusion
rules, without a choice of monoidal structure on the functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
namespace FusionChannels
open CategoryTheory
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] (N : FusionChannels I)

/-- Tensor on the left before any choice of recoupling. -/
def leftProduct (V : GradedVec k I) : GradedVec k I ⥤ GradedVec k I where
  obj := N.tensor V
  map f := N.tensorHom (𝟙 V) f
  map_id := N.tensorHom_id V
  map_comp f g := by rw [N.tensorHom_comp,Category.id_comp]

/-- Tensor on the right before any choice of recoupling. -/
def rightProduct (V : GradedVec k I) : GradedVec k I ⥤ GradedVec k I where
  obj X := N.tensor X V
  map f := N.tensorHom f (𝟙 V)
  map_id X := N.tensorHom_id X V
  map_comp f g := by rw [N.tensorHom_comp,Category.id_comp]

instance (V : GradedVec k I) : (N.leftProduct V).Additive where
  map_add := fun {_ _ f g} => N.tensorHom_id_add f g

instance (V : GradedVec k I) : (N.rightProduct V).Additive where
  map_add := fun {_ _ f g} => N.tensorHom_add_id f g

end FusionChannels

namespace TemperleyLieb
open CategoryTheory CategoryTheory.Semisimple Limits
open SlTwo
attribute [local instance] Abelian.hasFiniteBiproducts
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

private theorem compare_additive {A D : Type*} [Category* A] [Preadditive A]
    [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {I : Type*} {X : I → A} {Z : A} (d : Decomposition X Z)
    (F G : A ⥤ D) [F.Additive] [G.Additive] (e : ∀ i, Nonempty (F.obj (X i) ≅ G.obj (X i))) :
    Nonempty (F.obj Z ≅ G.obj Z) := by
  obtain ⟨b,h,⟨hb⟩⟩ := d.exists_bicone
  rw [← h]
  exact ⟨biproduct.uniqueUpToIso _ (isBilimitOfPreserves F hb) ≪≫
    biproduct.mapIso (fun i => (e (d.idx i)).some) ≪≫
    (biproduct.uniqueUpToIso _ (isBilimitOfPreserves G hb)).symm⟩

/-- For a biadditive target product it suffices to compare the products
of two Jones–Wenzl generators. -/
theorem tensorComparison {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
    (F : C ⥤ A) [F.Additive] (L R : A → A ⥤ A)
    [∀ X, (L X).Additive] [∀ X, (R X).Additive]
    (e : ∀ X Y, (L X).obj Y = (R Y).obj X)
    (pair : ∀ a b : Weight k,
      Nonempty (F.obj ((Q).obj (karoubiTensor (P a.val) (P b.val))) ≅
        (L (F.obj ((Q).obj (P a.val)))).obj (F.obj ((Q).obj (P b.val)))))
    (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      (L (F.obj ((Q).obj U))).obj (F.obj ((Q).obj V))) := by
  have d := (karoubiQuotient_schur ℂ δ (k+1) (loop_values k).1 (loop_values k).2).2.2.2
  rw [e]
  apply compare_additive (d ((Q).obj U)).some (fusionRight V ⋙ F) (F ⋙ R (F.obj ((Q).obj V)))
  intro a
  simp only [Functor.comp_obj, ← e]
  exact compare_additive (d ((Q).obj V)).some (fusionLeft (P a.val) ⋙ F)
    (F ⋙ L (F.obj ((Q).obj (P a.val)))) (pair a)

/-- Products of arbitrary summands are carried to the sl₂ channel
product, without a choice of associator. -/
theorem slTwoFunctor_channels (hk : 1 ≤ k)
    (U V : Idempotents.Karoubi (TLCat ℂ δ)) :
    let F := slTwoFunctor k
    Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
      (channels k).tensor (F.obj ((Q).obj U)) (F.obj ((Q).obj V))) := by
  refine tensorComparison k (slTwoFunctor k) (channels k).leftProduct (channels k).rightProduct
    (fun _ _ => rfl) (fun a b => ?_) U V
  exact ⟨(tensorLines k hk a b).some ≪≫
    ((channels k).rightProduct _).mapIso (lineIso k a).symm ≪≫
    ((channels k).leftProduct _).mapIso (lineIso k b).symm⟩

open MonoidalCategory

/-- A fully faithful additive linear realization into the modular category SU(2)ₖ.
The comparisons of tensor products are objectwise. -/
theorem exists_su2_realization (hk : 1 ≤ k) :
    ∃ (F : C ⥤ SU2 k) (_ : F.Additive), F.Linear ℂ ∧ F.Full ∧ F.Faithful ∧
      (∀ a : Weight k, Nonempty (F.obj ((Q).obj (P a.val)) ≅ SU2.line k a)) ∧
      ∀ U V : Idempotents.Karoubi (TLCat ℂ δ),
        Nonempty (F.obj ((Q).obj (karoubiTensor U V)) ≅
          F.obj ((Q).obj U) ⊗ F.obj ((Q).obj V)) :=
  ⟨slTwoFunctor k, inferInstanceAs (slTwoFunctor k).Additive,
    inferInstanceAs ((slTwoFunctor k).Linear ℂ), (slTwoFullyFaithful k).full,
    (slTwoFullyFaithful k).faithful, fun a => ⟨lineIso k a⟩, slTwoFunctor_channels k hk⟩

end TemperleyLieb
end CatLib
