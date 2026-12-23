/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:25:51 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.ExactSequence
public import CatLib.HopfAlgebra.QuasiRep.TrivialFiber
public import CatLib.HopfAlgebra.FiniteModuleRep.Monoidal
public import CatLib.TensorCategory.ExactSequence.Fiber

/-! # The standard fiber on the kernel of a quasi-Hopf exact sequence -/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory Limits MonoidalCategory FiniteModuleRep
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

universe u
variable {k B C A : Type u} [Field k] [Ring B] [Ring C] [Ring A]
    [HopfAlgebra k B] [Algebra k C] [Algebra k A]
    {T : QuasiBialgebra k C} {Q : QuasiBialgebra k A}
    (f : Q.Hom (ofBialgebra k B)) (g : T.Hom Q)
local notation "i" => restrict k f.toAlgHom
local notation "F" => restrict k g.toAlgHom

/-- Inflation from the ordinary Hopf category into a twisted category. -/
@[instance_reducible] def Hom.inflateMonoidal :
    letI := Q.monoidalCategory
    (i).Monoidal := by
  let := Q.monoidalCategory
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := f.restrictUnitIso
    μIso := f.restrictTensorIso
    μIso_hom_natural_left := fun _ _ => hom_ext rfl
    μIso_hom_natural_right := fun _ _ => hom_ext rfl
    associativity := fun X Y Z => by
      apply hom_ext
      change (𝟙 (X.V ⊗ Y.V) ⊗ₘ 𝟙 Z.V) ≫ 𝟙 _ ≫ (α_ X.V Y.V Z.V).hom =
        (Q.associatorIso ((i).obj X) ((i).obj Y) ((i).obj Z)).hom.hom ≫
          (𝟙 X.V ⊗ₘ 𝟙 (Y.V ⊗ Z.V)) ≫ 𝟙 _
      erw [id_tensorHom_id (X.V ⊗ Y.V) Z.V, id_tensorHom_id X.V (Y.V ⊗ Z.V)]
      exact (((f.restrict_associator X Y Z).trans
        ((ofBialgebra k B).forget_associator rfl X Y Z))).symm
    left_unitality := fun X => by
      apply hom_ext
      change (λ_ X.V).hom = (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ 𝟙 X.V) ≫ 𝟙 _ ≫ (λ_ X.V).hom
      rw [id_tensorHom_id]
      rfl
    right_unitality := fun X => by
      apply hom_ext
      change (ρ_ X.V).hom = (𝟙 X.V ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{u} k))) ≫ 𝟙 _ ≫ (ρ_ X.V).hom
      rw [id_tensorHom_id]
      rfl }

theorem Hom.inflate_tensor :
    letI := Q.monoidalCategory
    letI := f.inflateMonoidal
    IsTensorFunctor k (i) := by
  let := Q.monoidalCategory
  let := f.inflateMonoidal
  exact { exactSeq := fun _ h => h.map_of_exact _ }

open UnitHom.Small
local notation "J" => (i) ⋙ (F)
local notation "U" => forget k B
local notation "V" => functor (C:=FiniteModuleRep k C) k
variable (a : QuasiAntipode T) (ha : Function.Bijective a.S)
  [FiniteDimensional k C] (h : ∀ z, f.toAlgHom (g.toAlgHom z) = algebraMap k B (T.counit z))

/-- On the kernel, every vector determines a unique morphism out of the unit. -/
def kernelVector (X : FiniteModuleRep k B) (x : X.V) : T.unit ⟶ (J).obj X :=
  unitVector _ (by
    intro z y
    change X.ρ (f.toAlgHom (g.toAlgHom z)) y = _
    rw [h,AlgHom.commutes]
    rfl) x

def kernelEquiv (X : FiniteModuleRep k B) : X.V ≃ₗ[k] (T.unit ⟶ (J).obj X) where
  toFun := kernelVector f g h X
  invFun t := t.hom.hom (1 : k)
  left_inv x := show (1:k) • x = x from one_smul k x
  right_inv t := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (show k from r) • t.hom.hom (1:k) = t.hom.hom r
    rw [← map_smul]
    exact congrArg t.hom.hom (mul_one (show k from r))
  map_add' x y := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact smul_add (show k from r) x y
  map_smul' r x := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact smul_comm (show k from z) r x

def kernelIso :
    letI := a.finiteTensorCategory ha
    (U) ≅ (J) ⋙ (V) := by
  let := a.finiteTensorCategory ha
  refine NatIso.ofComponents (fun X =>
    ((kernelEquiv f g h X).trans (coord k ((J).obj X))).toModuleIso) ?_
  intro X Y p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change coord k ((J).obj Y) (kernelVector f g h Y (p.hom.hom x)) =
    (V).map ((J).map p) (coord k ((J).obj X) (kernelVector f g h X x))
  rw [map_coord]
  congr 1
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact (map_smul p.hom.hom (show k from r) x).symm

open Functor.LaxMonoidal
open scoped TensorProduct

/-- The tensorator on coordinates sends a pair of vectors to their pure tensor. -/
theorem kernelMonoidal :
    letI := a.finiteTensorCategory ha
    letI := T.monoidalPreadditive
    letI := Q.monoidalCategory
    letI := f.inflateMonoidal
    letI := g.restrictMonoidal
    (kernelIso f g a ha h).hom.IsMonoidal := by
  let := a.finiteTensorCategory ha
  let := T.monoidalPreadditive
  let := Q.monoidalCategory
  let := f.inflateMonoidal
  let := g.restrictMonoidal
  constructor
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let X := 𝟙_ (FiniteModuleRep k B)
    change coord k ((J).obj X) (kernelVector f g h X r) =
      (V).map (ε (J)) (unitMap k r)
    rw [unitMap_apply,map_coord]
    congr 1
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact mul_comm (show k from z) (show k from r)
  · intro X Y
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change coord k ((J).obj (X ⊗ Y)) (kernelVector f g h (X ⊗ Y) (x ⊗ₜ[k] y)) =
      (V).map (μ (J) X Y) (tensorator k ((J).obj X) ((J).obj Y)
        (coord k ((J).obj X) (kernelVector f g h X x) ⊗ₜ[k]
         coord k ((J).obj Y) (kernelVector f g h Y y)))
    rw [tensorator_coord,map_coord]
    congr 1
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (show k from z) • (x ⊗ₜ[k] y) =
      ((1:k) • x) ⊗ₜ[k] ((show k from z) • y)
    rw [one_smul,TensorProduct.tmul_smul]

end CatLib.QuasiBialgebra
