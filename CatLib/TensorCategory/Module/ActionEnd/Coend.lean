/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:08:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.End
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.CategoryTheory.Abelian.FiniteRex

/-! # The left adjoint of the action and its coend -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category Opposite
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe v
variable (k : Type*) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

theorem orbit_rightAdjoint (m : M) : (actionRight C m).IsRightAdjoint := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  exact FiniteLeftAdjoint.isRightAdjoint k _

/-- The internal coHom in its covariant variable. -/
def coHom (m : M) : M ⥤ C :=
  let := orbit_rightAdjoint k C M m
  (actionRight C m).leftAdjoint

def coHomAdj (m : M) : coHom k C M m ⊣ actionRight C m :=
  let := orbit_rightAdjoint k C M m
  Adjunction.ofIsRightAdjoint _

variable [FiniteAbelianCategory k M]

omit [FiniteAbelianCategory k M] in
theorem action_preserves_limits : PreservesFiniteLimits (action k C M) := by
  let : PreservesFiniteLimits (action k C M ⋙ (rightExactLinear k M M).ι) :=
    preservesFiniteLimits_of_evaluation _ (fun m =>
      inferInstanceAs (PreservesFiniteLimits (actionRight C m)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (rightExactLinear k M M).ι

theorem action_rightAdjoint : (action k C M).IsRightAdjoint := by
  let := ProjectiveEvaluation.abelian k M M
  let := ProjectiveEvaluation.finiteAbelian k M M
  let := action_preserves_limits k C M
  exact FiniteLeftAdjoint.isRightAdjoint k _

def left : RightExactLinearFunctor k M M ⥤ C :=
  let := action_rightAdjoint k C M
  (action k C M).leftAdjoint

def leftAdj : left k C M ⊣ action k C M :=
  let := action_rightAdjoint k C M
  Adjunction.ofIsRightAdjoint _

variable {C M}
local notation "H" => coHom k C M
local notation "b" => coHomAdj k C M

omit [FiniteAbelianCategory k M] in
def coPrecompose {m n : M} (f : m ⟶ n) (x : M) : ((H) n).obj x ⟶ ((H) m).obj x :=
  (((b) n).homEquiv _ _).symm (((b) m).unit.app x ≫ ((H) m).obj x ⊴ₗ f)

omit [FiniteAbelianCategory k M] in
theorem transpose_pre {m n : M} (f : m ⟶ n) (x : M) {X : C} (g : ((H) m).obj x ⟶ X) :
    ((b) n).homEquiv _ _ (coPrecompose k f x ≫ g) = ((b) m).homEquiv _ _ g ≫ X ⊴ₗ f := by
  rw [Adjunction.homEquiv_naturality_right, coPrecompose,Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit,assoc,assoc]
  exact congrArg (((b) m).unit.app x ≫ ·) (action_exchange g f)

omit [FiniteAbelianCategory k M] in
def cointegrand (F : M ⥤ M) : Mᵒᵖ ⥤ M ⥤ C where
  obj m := F ⋙ (H) m.unop
  map {m n} f := {
    app x := coPrecompose k f.unop (F.obj x)
    naturality x y g := by
      apply (((b) m.unop).homEquiv _ _).injective
      change ((b) _).homEquiv _ _ (((H) m.unop).map (F.map g) ≫ _) =
        ((b) _).homEquiv _ _ (_ ≫ ((H) n.unop).map (F.map g))
      rw [Adjunction.homEquiv_naturality_left,transpose_pre,coPrecompose,Equiv.apply_symm_apply,
        ← comp_id (((H) n.unop).map (F.map g)),Adjunction.homEquiv_naturality_left,
        Adjunction.homEquiv_id,assoc] }
  map_id m := by
    apply NatTrans.ext
    funext x
    apply (((b) m.unop).homEquiv _ _).injective
    change ((b) m.unop).homEquiv _ _ (coPrecompose k (𝟙 m.unop) _) =
      ((b) m.unop).homEquiv _ _ (𝟙 _)
    rw [coPrecompose,Equiv.apply_symm_apply,Adjunction.homEquiv_unit]
    simp
    exact comp_id _
  map_comp {m n p} f g := by
    apply NatTrans.ext
    funext x
    apply (((b) m.unop).homEquiv _ _).injective
    change ((b) m.unop).homEquiv _ _ (coPrecompose k (g.unop ≫ f.unop) (F.obj x)) =
      ((b) m.unop).homEquiv _ _ (coPrecompose k f.unop (F.obj x) ≫ coPrecompose k g.unop (F.obj x))
    rw [transpose_pre,coPrecompose,coPrecompose,Equiv.apply_symm_apply,
      Equiv.apply_symm_apply,assoc,actionHomRight_comp]


variable {L : RightExactLinearFunctor k M M ⥤ C} (a : L ⊣ action k C M)
  (F : RightExactLinearFunctor k M M)

def injection (m : M) : ((H) m).obj (F.obj.obj m) ⟶ L.obj F :=
  (((b) m).homEquiv _ _).symm ((a.unit.app F).hom.app m)

omit [FiniteAbelianCategory k M] in
theorem at_injection {X : C} (p : L.obj F ⟶ X) (m : M) :
    ((b) m).homEquiv _ _ (injection k a F m ≫ p) = (a.homEquiv F X p).hom.app m := by
  rw [Adjunction.homEquiv_naturality_right,injection,Equiv.apply_symm_apply,
    Adjunction.homEquiv_unit]
  rfl

def cowedge : Cowedge (cointegrand k (C := C) F.obj) :=
  Cowedge.mk (L.obj F) (injection k a F) fun i j f => by
    apply (((b) j).homEquiv _ _).injective
    change ((b) j).homEquiv _ _ (coPrecompose k f _ ≫ injection k a F i) =
      ((b) j).homEquiv _ _ (((H) j).map (F.obj.map f) ≫ injection k a F j)
    rw [transpose_pre,Adjunction.homEquiv_naturality_left,injection,injection,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ((a.unit.app F).hom.naturality f).symm

def fromCowedge (w : Cowedge (cointegrand k (C := C) F.obj)) :
    F ⟶ (action k C M).obj w.pt := ObjectProperty.homMk {
  app m := ((b) m).homEquiv _ _ (w.π m)
  naturality i j f := by
    have e := congrArg (((b) j).homEquiv (F.obj.obj i) w.pt) (Cowedge.condition w f)
    change ((b) j).homEquiv _ _ (coPrecompose k f _ ≫ w.π i) =
      ((b) j).homEquiv _ _ (((H) j).map (F.obj.map f) ≫ w.π j) at e
    rw [transpose_pre,Adjunction.homEquiv_naturality_left] at e
    exact e.symm }

/-- Theorem 3.5. The legs transpose the unit of the left adjunction. -/
def isColimit : IsColimit (cowedge k a F) := by
  refine Multicofork.IsColimit.mk _ (fun w => (a.homEquiv F w.pt).symm (fromCowedge k F w)) ?_ ?_
  · intro w i
    apply (((b) i).homEquiv _ _).injective
    change ((b) i).homEquiv _ _ (injection k a F i ≫ _) = _
    rw [at_injection,Equiv.apply_symm_apply]
    rfl
  · intro w g e
    apply (a.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext i
    rw [← at_injection]
    exact congrArg (((b) i).homEquiv _ w.pt) (e i)

theorem hasCoend : HasCoend (cointegrand k (C := C) F.obj) :=
  ⟨⟨cowedge k (leftAdj k C M) F,isColimit k (leftAdj k C M) F⟩⟩

end CatLib.ActionEnd
