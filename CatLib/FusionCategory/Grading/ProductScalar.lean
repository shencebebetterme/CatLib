/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:22:04 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTensorator
public import CatLib.FusionCategory.Grading.PicardProductIso
public import CatLib.TensorCategory.Module.BimoduleProductMap

@[expose] public section

/-! # Scalar tensorators as changes of the balanced products

The scalar quotient acts over the identity bimodule equivalences.
Keeping the comparison of the two balanced functors makes it a special
case of a change of all products.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace PicardMultiplication

variable (P : PicardMultiplication k G B)
namespace BalancedTensorator
variable {P} (t : P.BalancedTensorator)

/-- A scalar change fixes the categories, retaining the actual balanced square. -/
def change (g h : G) :=
  (P.product g h).outer.identityChange
    (i := t.iso g h) (b' := (P.product g h).outer)
    ⟨t.left g h, fun c m n => t.right g h m n c⟩

def productIso : P.ProductIso P where
  J _ := .refl B B _
  i g h := (t.change g h).i
  linear g h := (t.change g h).linear

theorem productIso_app (g h : G) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    (t.productIso.app g h m n).hom = (t.iso g h).hom.hom.app (m,n) :=
  (P.product g h).outer.identityChange_app (i := t.iso g h) (b' := (P.product g h).outer)
    ⟨t.left g h, fun c m n => t.right g h m n c⟩ m n
end BalancedTensorator

namespace ProductIso

/-- An identity equivalence equipped with a scalar tensorator. -/
def scalar (q : G → G → kˣ) := (BalancedTensorator.scalar P q).productIso

variable (q : G → G → kˣ)
theorem scalar_app (g h : G) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    ((scalar P q).app g h m n).hom =
      q g h • 𝟙 ((P.product g h).tensor.obj.toFunctor.obj (m,n)) :=
  (BalancedTensorator.scalar P q).productIso_app g h m n

theorem scalar_appTo {g h l : G} (e : g*h = l)
    (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    ((scalar P q).appTo e m n).hom = q g h • 𝟙 ((P.productTo e).tensor.obj.toFunctor.obj (m,n)) := by
  subst l
  exact scalar_app P q g h m n

theorem scalar_intertwines_scale (a : P.Reassociation)
    (j l : G → G → G → kˣ) (e : IsAssociatorGauge j l q) :
    (scalar P q).Intertwines (P.scale a l) (P.scale a j) := by
  intro g h u m n p
  have w := e g h u
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq'] at w
  let F := (P.product g (h*u)).tensor.obj.second m
  let H := (P.productTo (mul_assoc g h u)).tensor.obj.first p
  let : F.Linear k := ((P.product g (h*u)).tensor.property.2 m).2
  let : H.Linear k := ((P.productTo (mul_assoc g h u)).tensor.property.1 p).2
  erw [scalar_app, scalar_app, scalar_appTo, scalar_app]
  change (P.scale a l g h u).hom.app (m,n,p) ≫ (q g (h*u) • 𝟙 _) ≫ F.map (q h u • 𝟙 _) =
    (q (g*h) u • 𝟙 _) ≫ H.map (q g h • 𝟙 _) ≫ (P.scale a j g h u).hom.app (m,n,p)
  rw [F.map_units_smul, H.map_units_smul, F.map_id, H.map_id, scale_app, scale_app]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp,
    smul_smul]
  congr 1
  · convert w.symm using 1 <;> ac_rfl
  · erw [Category.comp_id, Category.id_comp]

variable {P}
theorem scalar_intertwines (a b : P.CoherentReassociation)
    (h : P.TensoratorCommutes a.val b.val q) :
    (scalar P q).Intertwines b.val a.val := by
  obtain ⟨j,e,-⟩ := a.property.1.existsUnique_scale b.property.1
  have w := P.tensorator_scale_iff a.val 1 j q
  rw [P.scale_one, e, TensorReassociation.GradedStructure.intertwines_iff] at w
  have t := scalar_intertwines_scale P q a.val 1 j (w.mp h)
  rwa [P.scale_one,e] at t

end ProductIso

namespace CoherentReassociation
variable {P}
theorem exists_productIso_of_classOf_eq (a b : P.CoherentReassociation)
    (e : classOf a = classOf b) :
    ∃ j : P.ProductIso P, j.Intertwines a.val b.val := by
  obtain ⟨q,h⟩ := Quotient.exact e.symm
  exact ⟨_, ProductIso.scalar_intertwines q b a h⟩
end CoherentReassociation
end PicardMultiplication
end CatLib
