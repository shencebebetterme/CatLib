/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 14:31:38 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Regular
public import CatLib.TensorCategory.ExactSequence.Centrality.KernelFiber
public import CatLib.TensorCategory.Tannaka.SplitBasis

/-! # The regular orbit from the split induced Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Category
open UnitHom.Small Functor.LaxMonoidal Tannaka MatrixCoefficient
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
namespace KernelOrbit
open TensorExactSequence TensorFunctor

variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category* D]
    [TensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] {L : D ⥤ C}
    (a : L ⊣ F) (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F)

set_option maxHeartbeats 650000 in
theorem of_characters (sep : ∀ z : (kernelHopf k a n d).val,
    (∀ χ : (kernelHopf k a n d).val →ₐ[k] k, χ z = 0) → z = 0) :
    ∃ (H : Type (u+1)) (_ : Group H), Finite H ∧ Nonempty (KernelOrbit k F H) := by
  let p := TensorFunctor.kernel k F
  let := p.isMonoidal
  let := p.tensorCategory k
  let := finite_kernel k a n d
  let : FiniteTensorCategory k (tensorKernel F).FullSubcategory := { }
  let := p.tensor_inclusion k
  let i := (tensorKernel F).ι
  let s := TensorExactSequence.of_kernel n d
  let W := fiber k (i := i) (F := F)
  let : W.Monoidal := s.fiberMonoidal k
  let h := s.isFiber k
  let := p.rigidCategory
  let : W.Linear k := h.linear
  let : W.Additive := inferInstanceAs ((i ⋙ F) ⋙ functor (C := D) k).Additive
  let : HasCoend (bifunctor W) := (s.kernelPair k).toRingFiberPair.coendExists
  let f (X) : FiniteDimensional k (W.obj X) := h.finite _
  have hf (r : Representative W) : Submodule.span k (Set.range r.orbit) = ⊤ :=
    r.orbit_spans sep
  have unit : (ε W).hom (1 : k) = coord k _ (ε (i ⋙ F)) := by
    change (functor k).map (ε (i ⋙ F)) (unitMap k 1) = _
    rw [unitMap_apply,one_smul,map_coord,id_comp]
  have tensor (X Y : (tensorKernel F).FullSubcategory) (x : 𝟙_ D ⟶ (i ⋙ F).obj X)
      (y : 𝟙_ D ⟶ (i ⋙ F).obj Y) :
      (μ W X Y).hom (coord k _ x ⊗ₜ[k] coord k _ y) =
        coord k _ ((λ_ _).inv ≫ (x ⊗ₘ y) ≫ μ (i ⋙ F) X Y) := by
    change (functor k).map (μ (i ⋙ F) X Y) (tensorator k _ _ _) = _
    rw [tensorator_coord,map_coord,assoc]
  obtain ⟨H,gr,P,q,m,b,fin,orbit,rep,one,mul,nat,un,tens⟩ :=
    regular_of_span k (i ⋙ F) h hf unit tensor
  refine ⟨H,gr,fin,⟨{
    move := fun g _ x => m g ⟨_,x⟩
    one := fun {X} x => one ⟨X,x⟩
    mul := fun g j {X} x => mul g j ⟨X,x⟩
    natural := fun g {X Y} x y f => nat g ⟨X,x⟩ ⟨Y,y⟩ (ObjectProperty.homMk f)
    unit := ?_
    tensor := ?_
    P := P.obj
    trivial := P.property
    point := q
    represents := fun X x => (rep ⟨X,x⟩).comp
      ((tensorKernel F).fullyFaithfulι.homEquiv (X := P) (Y := ⟨X,x⟩)).symm.bijective
    basis := b
    orbit := orbit }⟩⟩
  · intro g
    have e : ε (i ⋙ F) = ε F := by
      rw [comp_ε]
      change ε F ≫ F.map (𝟙 _) = _
      rw [F.map_id,comp_id]
    specialize un g
    erw [e] at un
    exact un
  · intro g X Y x y v l
    specialize tens g ⟨X,x⟩ ⟨Y,y⟩ v l
    have e : μ (i ⋙ F) ⟨X,x⟩ ⟨Y,y⟩ = μ F X Y := by
      rw [comp_μ]
      change μ F X Y ≫ F.map (𝟙 _) = _
      rw [F.map_id,comp_id]
    rw [e] at tens
    exact tens

end KernelOrbit
end CatLib
