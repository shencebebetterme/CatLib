/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:14:38 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Translations

/-! # The regular basis of a represented fiber functor

The orbit of the universal vector under `Aut⊗(F)` is precisely the set
of group-like elements of `F(P)`. In characteristic zero, if the ordinary
flip lifts and the field is algebraically closed, this orbit is a basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open Coalgebra

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]

/-- The group `Aut⊗(F)`, using Mathlib's category of lax monoidal functors. -/
abbrev TensorAut (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] := Aut (LaxMonoidalFunctor.of F)

namespace Representative
variable [Preadditive C] [Linear k C] (r : Representative F)
attribute [local instance] coalgebra

/-- Evaluation `g ↦ g_P(v)` at the universal vector. -/
def orbit (g : TensorAut F) : F.obj r.P := (g.asIso.hom.hom.app r.P).hom r.point

theorem orbit_injective : Function.Injective r.orbit := by
  intro g h eq
  have gh : g.asIso.hom.hom = h.asIso.hom.hom :=
    (r.act_eq g.asIso.hom.hom).symm.trans ((congrArg r.act eq).trans (r.act_eq h.asIso.hom.hom))
  exact Aut.ext (Iso.ext (LaxMonoidalFunctor.hom_ext gh))

theorem orbit_groupLike (g : TensorAut F) : IsGroupLikeElem k (r.orbit g) := by
  let a : F ⟶ F := g.asIso.hom.hom
  have ha : NatTrans.IsMonoidal a := g.asIso.hom.isMonoidal
  have nat {X : C} (f : r.P ⟶ X) : (F.map f).hom (r.orbit g) = (a.app X).hom (r.e X f) := by
    rw [← r.map_point]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.naturality f).symm) r.point
  constructor
  · change (η F).hom ((F.map ((r.e _).symm ((ε F).hom (1 : k)))).hom (r.orbit g)) = 1
    rw [nat, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (show
      (ε F ≫ a.app (𝟙_ C)) ≫ η F = 𝟙 _ by rw [ha.unit, Functor.Monoidal.ε_η])) (1 : k)
  · change (δ F _ _).hom ((F.map ((r.e _).symm
      ((μ F r.P r.P).hom (r.point ⊗ₜ[k] r.point)))).hom (r.orbit g)) = _
    rw [nat, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (show
      (μ F r.P r.P ≫ a.app (r.P ⊗ r.P)) ≫ δ F _ _ = (a.app r.P ⊗ₘ a.app r.P) by
        rw [ha.tensor, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]))
      (r.point ⊗ₜ[k] r.point)

theorem orbit_independent : LinearIndependent k r.orbit :=
  linearIndep_groupLikeVal.comp (fun g => ⟨r.orbit g, r.orbit_groupLike g⟩)
    (fun _ _ eq => r.orbit_injective (congrArg GroupLike.val eq))

include r in
/-- Finiteness of the group of tensor automorphisms uses only finiteness
of the representing coalgebra, in arbitrary characteristic. -/
theorem finite [FiniteDimensional k (F.obj r.P)] : Finite (TensorAut F) :=
  r.orbit_independent.finite

variable [RightRigidCategory C]

/-- In a rigid source every group-like comes from a tensor automorphism. -/
theorem range_orbit : Set.range r.orbit = {g | IsGroupLikeElem k g} := by
  ext g
  constructor
  · rintro ⟨a,rfl⟩
    exact r.orbit_groupLike a
  · intro hg
    let := r.isMonoidal_act hg
    exact ⟨asTensorAut (r.act g), r.act_point g⟩

variable [CharZero k] [FiniteDimensional k (F.obj r.P)]

/-- Translation by `g⁻¹` changes a tangent vector at `g` into a
coderivation at the identity. It therefore vanishes in characteristic zero. -/
theorem primitive_eq_zero (hf : LiftsFlip F) (g : F.obj r.P) (hg : IsGroupLikeElem k g)
    (t : F.obj r.P) (ht : comul t = g ⊗ₜ[k] t + t ⊗ₜ[k] g) : t = 0 := by
  let := r.cocommutative hf
  let := r.isMonoidal_act hg
  let := isIso_app (r.act g) r.P
  let G := ((r.act g).app r.P).hom
  let T := ((r.act t).app r.P).hom
  let D := T.comp (inv ((r.act g).app r.P)).hom
  have dg : D.comp G = T := by
    ext x
    change T (((r.act g).app r.P ≫ inv ((r.act g).app r.P)).hom x) = _
    rw [IsIso.hom_inv_id]
    rfl
  have coder (x : F.obj r.P) :
      comul (D x) = (D.lTensor _) (comul x) + (D.rTensor _) (comul x) := by
    obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso ((r.act g).app r.P)).2 x
    change comul (D (G y)) = (D.lTensor _) (comul (G y)) + (D.rTensor _) (comul (G y))
    rw [show D (G y) = T y from DFunLike.congr_fun dg y, r.translate_primitive ht y,
      r.translate_groupLike hg y]
    change _ = TensorProduct.map LinearMap.id D (TensorProduct.map G G (comul y)) +
      TensorProduct.map D LinearMap.id (TensorProduct.map G G (comul y))
    rw [TensorProduct.map_map, TensorProduct.map_map, dg, LinearMap.id_comp]
  have zero := coderivation_groupLike D coder g hg
  rw [← r.act_point g] at zero
  change D (G r.point) = 0 at zero
  rw [← LinearMap.comp_apply, dg] at zero
  exact (r.act_point t).symm.trans zero

/-- The regular basis `(g_P(v))_{g ∈ Aut⊗(F)}` of the representing coalgebra. -/
def basis [IsAlgClosed k] (hf : LiftsFlip F) : Module.Basis (TensorAut F) k (F.obj r.P) := by
  let := r.cocommutative hf
  exact Module.Basis.mk r.orbit_independent (by
    rw [r.range_orbit, span_groupLike (r.primitive_eq_zero hf)])

@[simp] theorem basis_apply [IsAlgClosed k] (hf : LiftsFlip F) (g : TensorAut F) :
    r.basis hf g = r.orbit g := by simp only [basis, Module.Basis.mk_apply]

end Representative
end CatLib.Tannaka
