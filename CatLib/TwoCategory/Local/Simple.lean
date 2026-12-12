module

public import CatLib.TwoCategory.Local.Adjoints
public import CatLib.TwoCategory.Local.Semisimple
public import CatLib.TwoCategory.Local.TwoVect.Regular

/-! # Simple objects and loop categories of local modules in 2Vect

Locality is closed under subobjects. In particular, restricting the
morphisms to the local ones preserves simplicity of the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type t} [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]
  (M N : BraidedModCat.{v,u} k C)

/-- The forgetful functor preserves and reflects simple 1-cells. -/
theorem simple_iff (F : M ⟶ N) : Simple F ↔ Simple F.obj := by
  let P := preserves M N
  let : P.ι.PreservesMonomorphisms := P.preservesMonomorphisms_ι_of_isNormalEpiCategory
  constructor
  · intro h
    constructor
    intro Y f _
    let Y' : P.FullSubcategory := ⟨Y, P.prop_of_mono f F.property⟩
    let f' : Y' ⟶ F := P.homMk f
    let : P.ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
    let : Mono f' := P.ι.mono_of_mono_map (show Mono (P.ι.map f') from inferInstanceAs (Mono f))
    change IsIso (P.ι.map f') ↔ P.ι.map f' ≠ 0
    rw [isIso_iff_of_reflects_iso f' P.ι, ne_eq, P.ι.map_eq_zero_iff, Simple.mono_isIso_iff_nonzero]
  · exact fun h => @Functor.simple_of_simple_obj _ _ _ _ _ _ P.ι _ _ _ _ F h

/-- Simplicity of a braided module category is detected on the underlying module. -/
theorem simpleObject_iff : SimpleObject M ↔ SimpleObject M.base :=
  simple_iff M M (𝟙 M)

/-- The category of local endofunctors is multifusion under composition. -/
@[instance_reducible] def localEnd : MultifusionCategory k (M ⟶ M) :=
  endMultifusion k M

variable (k) (D : Type u) [Category.{v} D] [MultifusionCategory k D] [BraidedCategory D]

/-- Connectedness test for the regular local module. -/
theorem simple_regular_iff : SimpleObject (regular k D) ↔ Simple (𝟙_ D) :=
  (simpleObject_iff _).trans (ModCat.simple_regular_iff k D)

/-- For simple tensor unit these loops form a fusion category. -/
@[instance_reducible] def regularFusion [Simple (𝟙_ D)] :
    FusionCategory k (regular k D ⟶ regular k D) := by
  let : SimpleObject (regular k D) := (simple_regular_iff k D).mpr inferInstance
  exact endFusion k _

end CatLib.TwoCategory.TwoVect.BraidedModCat
