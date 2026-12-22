/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:07:08 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.CategoryTheory.Abelian.Subquotients

/-! # Restriction of finite group representations to a subgroup

Embed each H-representation V into the restriction of the G-representation
of V-valued functions on G. Extend the orbit map by zero outside H.
The construction works in arbitrary characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] (H : Subgroup G)

/-- Restrict a finite-dimensional representation from G to H. -/
abbrev restrict : FDRep k G ⥤ FDRep k H := Action.res _ H.subtype

/-- Restriction has the identity comparison maps on underlying spaces. -/
@[instance_reducible] def precomposeMonoidal {L : Type u} [Group L] (f : L →* G) :
    (show FDRep k G ⥤ FDRep k L from Action.res _ f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; rw [Iso.refl_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp]; rfl
    μIso_hom_natural_right := by intros; rw [Iso.refl_hom, Iso.refl_hom,
      Category.comp_id, Category.id_comp]; rfl
    associativity := by intros; simp; rfl
    left_unitality := by intros; simp; rfl
    right_unitality := by intros; simp; rfl }

@[instance_reducible] def restrictMonoidal : (restrict k H).Monoidal :=
  precomposeMonoidal k H.subtype

/-- Transport representations along a group isomorphism. -/
theorem equivalent_of_iso {L : Type u} [Group L] (f : L ≃* G) :
    ∃ E : FDRep k G ≌ FDRep k L, E.functor.Linear k ∧ E.functor.Additive ∧
      Nonempty E.functor.Monoidal := by
  let E : FDRep k G ≌ FDRep k L := Action.resEquiv _ f
  let : E.functor.Additive := ⟨by intros; rfl⟩
  exact ⟨E,⟨by intros; rfl⟩,inferInstance,⟨precomposeMonoidal k f.toMonoidHom⟩⟩

private def translations (V : FDRep k H) : Representation k G (G → V) where
  toFun g := {
    toFun f x := f (x*g)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  map_one' := by apply LinearMap.ext; intro f; funext x; change f (x*1) = f x; rw [mul_one]
  map_mul' g h := by apply LinearMap.ext; intro f; funext x; change f (x*(g*h)) = f ((x*g)*h); rw [mul_assoc]

private def orbit (V : FDRep k H) : V →ₗ[k] (G → V) where
  toFun v x := if hx : x ∈ H then V.ρ ⟨x,hx⟩ v else 0
  map_add' := by intros; ext x; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intros; ext x; simp only [Pi.smul_apply, RingHom.id_apply]; split <;> simp

private theorem orbit_injective (V : FDRep k H) : Function.Injective (orbit k H V) := by
  intro x y h
  have t := congrFun h 1
  change (if h : (1 : G) ∈ H then V.ρ ⟨1,h⟩ x else 0) =
    (if h : (1 : G) ∈ H then V.ρ ⟨1,h⟩ y else 0) at t
  rw [dite_eq_left H.one_mem,dite_eq_left H.one_mem] at t
  change V.ρ 1 x = V.ρ 1 y at t
  simpa using t

private theorem orbit_equivariant (V : FDRep k H) (h : H) (v : V) (x : G) :
    orbit k H V (V.ρ h v) x = orbit k H V v (x*h) := by
  by_cases hx : x ∈ H
  · have hx' := H.mul_mem hx h.property
    simp only [orbit,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hx,dite_eq_left hx']
    exact (congrArg (fun f : Module.End k V => f v) (map_mul V.ρ ⟨x,hx⟩ h)).symm
  · have hx' : x * h.val ∉ H := fun t => hx ((H.mul_mem_cancel_right h.property).mp t)
    simp [orbit,hx,hx']

variable [Finite G]

/-- Every H-representation embeds in a restricted G-representation. -/
theorem restrict_dominant : IsDominant (restrict k H) := by
  intro V
  let X := FDRep.of (translations k H V)
  let i : V ⟶ (restrict k H).obj X :=
    ⟨InducedCategory.homMk (ModuleCat.ofHom (orbit k H V)), by
      intro h
      apply InducedCategory.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      exact funext (orbit_equivariant k H V h v)⟩
  refine ⟨X,V,i,𝟙 _,⟨?_⟩,inferInstance⟩
  intro W f g eq
  apply Action.hom_ext
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  exact orbit_injective k H V
    (DFunLike.congr_fun (congrArg (fun a => a.hom.hom.hom) eq) w)

end CatLib.FiniteGroupRepresentations
