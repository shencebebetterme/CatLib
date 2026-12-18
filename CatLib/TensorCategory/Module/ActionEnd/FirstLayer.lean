/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:33:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Subcategory
public import CatLib.TensorCategory.Module.ActionEnd.Serre
public import CatLib.CategoryTheory.Semisimple.Closure

/-! # The first layer of the class function filtration -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
section
variable (k : Type*) [Field k] (M : Type*) [Category* M] [Abelian M] [Linear k M]
  [FiniteAbelianCategory k M]

def first (_ : Type*) : ObjectProperty M := fun X => IsFiniteSemisimple X

instance : (first M k).IsClosedUnderIsomorphisms where
  of_iso e h := IsFiniteSemisimple.of_iso h e.symm

instance : (first M k).IsClosedUnderSubobjects where
  prop_of_mono f _ h := IsFiniteSemisimple.subquotient (LocallyFinite.finite_length (k := k))
    h ⟨_,f,𝟙 _,inferInstance,inferInstance⟩

instance : (first M k).IsClosedUnderQuotients where
  prop_of_epi f _ h := (IsFiniteSemisimple.quotient h f (LocallyFinite.finite_length (k := k) _)).1

instance : (first M k).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    let := Fintype.ofFinite J
    apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
    rintro _ ⟨G,hG⟩
    let Y := G.obj ∘ Discrete.mk
    let e : limit G ≅ ⨁ Y := HasLimit.isoOfNatIso Discrete.natIsoFunctor ≪≫
      (biproduct.isoProduct Y).symm
    exact (IsFiniteSemisimple.biproduct Y (fun i => hG ⟨i⟩)).of_iso e

instance : (first M k).ContainsZero where
  exists_zero := by
    let V : Fin 0 → M := Fin.elim0
    exact ⟨⨁ V,(IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun i => i.elim0),
      IsFiniteSemisimple.of_simples V fun i => i.elim0⟩
end

universe v

variable (k : Type*) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M] [IsAlgClosed k]
variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

variable (Q : ObjectProperty M) [Q.ContainsZero] [Q.IsClosedUnderSubobjects]
    [Q.IsClosedUnderQuotients] [Q.IsClosedUnderFiniteProducts]


variable {M}

/-- The space of class functions factoring through a given quotient end. -/
def layer : Submodule k (ClassFunctions k C M) :=
  LinearMap.range (Linear.leftComp k (𝟙_ C) (reduction k C P))

omit [IsAlgClosed k] in
theorem layer_mono (h : Q ≤ P) : layer k C Q ≤ layer k C P := by
  rintro _ ⟨f,rfl⟩
  exact ⟨(restrictEnd k C P Q h).hom ≫ f,
    (assoc _ _ _).symm.trans (congrArg (· ≫ f) (reduction_fac k C P Q h))⟩

local notation "U" => first M k
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    [Fintype (SimpleClass M)]
open ModuleInternalHom

def head (i : SimpleClass M) : (U).FullSubcategory := ⟨i.rep,IsFiniteSemisimple.of_simple _⟩

/-- Simple projections of the semisimple end. -/
def coordinates : (subcategoryEnd k C U).X ⟶ ⨁ (fun i : SimpleClass M => H i.rep i.rep) :=
  biproduct.lift fun i => component k U C h (head k i)

omit [IsAlgClosed k] in
instance coordinates_mono : Mono (coordinates k C h) where
  right_cancellation {X} f g e := by
    apply (restrictedEquiv k U C X).injective
    let a := restrictedEquiv k U C X f
    let b := restrictedEquiv k U C X g
    have hs (i : SimpleClass M) : a.app (head k i) = b.app (head k i) := by
      have eq := e =≫ biproduct.π _ i
      rw [assoc,assoc,coordinates,biproduct.lift_π] at eq
      exact (component_eq k U C h f (head k i)).symm.trans
        ((congrArg (actingHomEquiv (h i.rep i.rep) X) eq).trans (component_eq k U C h g (head k i)))
    apply NatTrans.ext
    funext Y
    apply Semisimple.map_ext_simple (actionLeft M X) (show IsFiniteSemisimple Y.obj from Y.property)
    intro i u
    let v : head k i ⟶ Y := (U).homMk u
    exact (a.naturality v).trans ((congrArg (· ≫ v.hom) (hs i)).trans (b.naturality v).symm)

theorem coordinates_iso (ex : IsExactModuleAction C M) : IsIso (coordinates k C h) := by
  let V := fun i : SimpleClass M => H i.rep i.rep
  obtain ⟨W⟩ := EnoughProjectives.presentation (⨁ V)
  let v (i : SimpleClass M) := actingHomEquiv (h i.rep i.rep) W.p (W.f ≫ biproduct.π V i)
  obtain ⟨f,hf⟩ := InternalTrace.simpleValues ex (split_of_isAlgClosed M k) W.p v
  have eq : (f ≫ reduction k C U) ≫ coordinates k C h = W.f := by
    apply biproduct.hom_ext
    intro i
    rw [assoc, coordinates, biproduct.lift_π, assoc]
    change f ≫ (right k C M).map (quotient k U) ≫ component k U C h (head k i) = _
    rw [reduction_component]
    apply (actingHomEquiv (h i.rep i.rep) W.p).injective
    exact (at_projection h (adj k C M) (𝟙_ _) f i.rep).trans (hf i)
  let := epi_of_epi_fac eq
  exact isIso_of_mono_of_epi _

end CatLib.ActionEnd
