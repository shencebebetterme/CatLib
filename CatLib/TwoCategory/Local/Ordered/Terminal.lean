/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:19 +08:00
-/
module

public import CatLib.TwoCategory.Local.Ordered.Quotient
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Simple

/-! # Terminal condensation and the limits of the ordered model

An ordered condensation has trivial local 2-category precisely when
the algebra is absorbing. This tests the terminality condition inspired
by Décoppet–Xu §3.3 (https://arxiv.org/abs/2307.02843) in the ordered
setting. The terminal target here is the one-object ordered Gray monoid.
The linear fusion notion of Lagrangian algebra has a different target.
Indeed, local zero objects force the whole order to collapse and no
identity 1-cell in this model can be simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered.Alg
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {P : Type u} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {S T U V : Alg P}
attribute [local instance] orderedThin

namespace Local

local instance : MulLeftMono Unit where
  elim _ _ _ _ := (Subsingleton.elim _ _).le
local instance : MulRightMono Unit where
  elim _ _ _ _ := (Subsingleton.elim _ _).le

/-- The one-object ordered Gray monoid with its unique crossing. -/
def terminalBraiding : Braiding (gray Unit) := braidingOfComm mul_comm

variable (S : Alg P) (b : Braiding (gray P))

/-- If right multiplication by `S` absorbs everything, the only local
object is the regular module and the local 2-category is terminal. -/
def terminal (h : ∀ x : P, x * S.obj = S.obj) :
    StrictBraidedEquivalence (braiding S b) terminalBraiding := by
  letI := (trivial_iff S b).mpr h
  let e : S.Local b ≃o Unit := {
    toFun := fun _ => ()
    invFun := fun _ => 1
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => rfl
    map_rel_iff' := fun {_ _} => ⟨fun _ => (Subsingleton.elim _ _).le, fun _ => le_rfl⟩ }
  exact Thin.bundle (liftEquivalence e)
    (lift_strictBraided _ (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _) _ _)

/-- A biequivalence to a one-object target forces arrows between
every pair of local objects. -/
theorem trivial_of_biequivalence (e : Biequivalence (LocallyDiscrete (S.Local b))
    (LocallyDiscrete Unit)) : Subsingleton (S.Local b) := by
  have h (x y : S.Local b) : x ≤ y := by
    let f : e.functor.obj ⟨x⟩ ⟶ e.functor.obj ⟨y⟩ :=
      eqToHom (LocallyDiscrete.ext (Subsingleton.elim _ _))
    let _ := e.isBiequivalence.onHom ⟨x⟩ ⟨y⟩
    exact leOfHom (((e.functor.mapFunctor ⟨x⟩ ⟨y⟩).inv.obj f).as)
  exact ⟨fun x y => le_antisymm (h x y) (h y x)⟩

theorem terminal_iff :
    Nonempty (StrictBraidedEquivalence (braiding S b) terminalBraiding) ↔
      ∀ x : P, x * S.obj = S.obj :=
  ⟨fun ⟨e⟩ => (trivial_iff S b).mp (trivial_of_biequivalence S b e.equiv),
    fun h => ⟨terminal S b h⟩⟩

/-- The absorbing algebra, when it exists, is unique. -/
theorem boundary_unique {T : Alg P}
    (h : Nonempty (StrictBraidedEquivalence (braiding S b) terminalBraiding))
    (k : Nonempty (StrictBraidedEquivalence (braiding T b) terminalBraiding)) : S = T :=
  eq_of_obj (((terminal_iff S b).mp h T.obj).symm.trans
    ((commute_of_braiding b _ _).trans ((terminal_iff T b).mp k S.obj)))

/-- All interfaces from a terminal boundary to any other algebra
are equivalent to the unique interface carried by the absorbing
object. This uses the right action on the interface. -/
def boundaryInterfaces (T : Alg P)
    (h : Nonempty (StrictBraidedEquivalence (braiding S b) terminalBraiding)) :
    Biequivalence (LocallyDiscrete (Interface S T)) (LocallyDiscrete Unit) := by
  have absorb := (terminal_iff S b).mp h
  have r : S.obj * S.obj = S.obj := absorb _
  let x := (interfaces S T).symm ⟨S.obj,absorb T.obj,r⟩
  have fixed (y : Interface S T) : y.obj = S.obj :=
    y.toRight.fixed.symm.trans (absorb _)
  exact liftEquivalence {
    toFun := fun _ => ()
    invFun := fun _ => x
    left_inv := fun y => Interface.ext (fixed y).symm
    right_inv := fun _ => rfl
    map_rel_iff' := fun {y z} => ⟨fun _ => ((fixed y).trans (fixed z).symm).le,
      fun _ => le_rfl⟩ }

end Local

open CategoryTheory.Limits
open scoped ZeroObject

/-- Nontrivial orders cannot even have zero objects in all hom categories.
In particular this obstructs the Abelian hypotheses of local finite
semisimplicity. -/
theorem collapse_of_local_zero (X : Type*) [PartialOrder X]
    [∀ x y : LocallyDiscrete X, HasZeroObject (x ⟶ y)] : Subsingleton X := by
  have h (x y : X) : x ≤ y :=
    leOfHom (0 : LocallyDiscrete.mk x ⟶ LocallyDiscrete.mk y).as
  exact ⟨fun x y => le_antisymm (h x y) (h y x)⟩

/-- The identity 1-cell of a locally discrete object cannot be simple
in any enrichment with zero morphisms. -/
theorem not_simple_identity {X : Type*} [Category* X] (x : LocallyDiscrete X)
    [HasZeroMorphisms (x ⟶ x)] : ¬ Simple (𝟙 x) := by
  intro h
  exact (Simple.mono_isIso_iff_nonzero (𝟙 (𝟙 x))).mp (by infer_instance)
    (Subsingleton.elim _ _)

section Supports
open scoped Pointwise
variable (G : Type*) [CommGroup G]

/-- Nonempty supports under pointwise multiplication. -/
def supports : Submonoid (Set G) where
  carrier := {s | s.Nonempty}
  one_mem' := Set.one_nonempty
  mul_mem' := by
    rintro s t ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x*y,Set.mul_mem_mul hx hy⟩

instance : MulLeftMono (supports G) where
  elim _ _ _ h := Set.mul_subset_mul_left h

instance : MulRightMono (supports G) where
  elim _ _ _ h := Set.mul_subset_mul_right h

/-- The whole group as an algebra in nonempty supports. -/
def whole : Alg (supports G) where
  obj := ⟨Set.univ,Set.univ_nonempty⟩
  alg := algebra (Set.subset_univ _) (Set.subset_univ _)

theorem whole_absorbs (x : supports G) : x * (whole G).obj = (whole G).obj := by
  obtain ⟨a,ha⟩ := x.property
  apply Subtype.ext
  change x.val * Set.univ = Set.univ
  exact Set.eq_univ_iff_forall.mpr fun g =>
    Set.mem_mul.mpr ⟨a,ha,a⁻¹ * g,Set.mem_univ _,mul_inv_cancel_left _ _⟩

/-- A nontrivial example of a terminal condensation. -/
def whole_terminal :
    StrictBraidedEquivalence (Local.braiding (whole G) (braidingOfComm mul_comm))
      Local.terminalBraiding :=
  Local.terminal _ _ (whole_absorbs G)

/-- The full support is the only terminal condensate in this model. -/
theorem whole_iff (A : Alg (supports G)) :
    Nonempty (StrictBraidedEquivalence
      (Local.braiding A (braidingOfComm mul_comm)) Local.terminalBraiding) ↔ A = whole G :=
  ⟨fun h => Local.boundary_unique A _ h ⟨whole_terminal G⟩,
    fun e => by subst A; exact ⟨whole_terminal G⟩⟩

/-- The ambient category has a genuine nonidentity arrow when `G` is nontrivial. -/
theorem whole_proper [Nontrivial G] : 1 < (whole G).obj := by
  refine lt_of_le_of_ne (unit_le (whole G).alg) ?_
  intro h
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  have e : (1 : Set G) = Set.univ := congrArg Subtype.val h
  exact ha (show a ∈ (1 : Set G) from e.symm ▸ Set.mem_univ a)

end Supports
end CatLib.TwoCategory.Gray.Ordered.Alg
