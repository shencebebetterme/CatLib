/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:27:51 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Enveloping
public import CatLib.TwoCategory.StateSum.Pivotal.WeakLoop

/-! # Spherical descent at the free bimodule

Chen's Theorem A, second implication, needs only the two partial tensor
pseudofunctors at the free bimodule and its dual. Bending through their
evaluation gives an equivalence on loops. The open twist comparison then
forces the restricted pivotal structure on `C` to be spherical.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.BimCat
open CategoryTheory Bicategory MonoidalOpposite DeligneTensorProduct StateSum
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
local notation "B" => BimCat k C
local notation "X" => free k C

/-- The partial tensor translations at the free bimodule suffice. The
object `I` carrying the evaluation need not be simple. -/
theorem spherical_of_loopTurn {P : Planar (B)} {R L : (B) ⥤ᵖ (B)}
    {D I : (B)} {p : L.obj D = R.obj (X)} {e : R.obj (X) ⟶ I}
    (c : Compatible P) (t : LoopTurn P R L (X) D p e) (sR : Preserves P R)
    (sL : Preserves P L) (b : (LoopTurn.cap R (X) rfl e).IsEquivalence) :
    AdmitsSphericalStructure C := by
  let := simple_free k C
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact ⟨_, (t.restrict_spherical c sR sL k b (freeAction k C)).isSpherical⟩

/-- In a Gray presentation, the cap equivalence follows from duality,
and open twist cancellation supplies the local turn. -/
theorem spherical_of_twistCancellation {G : Gray.MonoidStructure (B)}
    {S : Surface G} (lin : Gray.TensorLinear k G) (t : S.TwistCancellation) :
    AdmitsSphericalStructure C := by
  let := simple_free k C
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact ⟨_, (t.restrict_spherical k lin (freeAction k C)).isSpherical⟩

/-- Restrict at the image of the free bimodule in a Gray presentation. -/
theorem spherical_of_twistCancellation_of_biequivalence {A : Type*} [Bicategory A]
    [Bicategory.Strict A] [∀ U V : A, Abelian (U ⟶ V)] [∀ U V : A, Linear k (U ⟶ V)]
    [LocallyFiniteSemisimple k A] (e : Biequivalence (B) A)
    {G : Gray.MonoidStructure A} {S : Surface G} (lin : Gray.TensorLinear k G)
    (t : S.TwistCancellation) : AdmitsSphericalStructure C := by
  let := simple_free k C
  let := (freeActionFullyFaithful k C).full
  let := (freeActionFullyFaithful k C).faithful
  exact t.spherical_of_biequivalence k lin e (freeAction k C)

end CatLib.TwoCategory.BimCat
