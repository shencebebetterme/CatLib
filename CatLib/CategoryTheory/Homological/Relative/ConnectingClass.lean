/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:15:15 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.Class
public import Mathlib.Algebra.Homology.ConcreteCategory

/-! # The snake map on concrete cohomology representatives

The hypotheses are the two equations of the element chase. This
formulation uses actual vectors and the quotient onto Mathlib's
homology object.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace CochainOf
open HomologicalComplex

universe v
variable {k : Type*} [CommRing k] {M N : ℕ → ModuleCat.{v} k}
  (d : ∀ n, M n ⟶ M (n+1)) (sq : ∀ n, d n ≫ d (n+1) = 0)
  (e : ∀ n, N n ⟶ N (n+1)) (sq' : ∀ n, e n ≫ e (n+1) = 0)
  (n : ℕ)

local notation "K" => CochainComplex.of M d sq
local notation "T" => CochainComplex.of N e sq'

theorem map_classOf (φ : K ⟶ T) (x : cycles d n) (y : cycles e n)
    (h : φ.f n x.val = y.val) :
    homologyMap φ n (classOf d sq n x) = classOf e sq' n y := by
  apply (ModuleCat.mono_iff_injective ((T).homologyι n)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, homologyι_naturality, ConcreteCategory.comp_apply,
    classOf_ι, classOf_ι, ← ConcreteCategory.comp_apply, p_opcyclesMap,
    ConcreteCategory.comp_apply, h]

variable {B : CochainComplex (ModuleCat.{v} k) ℕ}
  {i : CochainComplex.of M d sq ⟶ B} {p : B ⟶ CochainComplex.of N e sq'} {w : i ≫ p = 0}
  (h : (ShortComplex.mk i p w).ShortExact)

theorem δ_classOf (z : cycles e n) (b : B.X n) (hb : p.f n b = z.val)
    (x : cycles d (n+1)) (hx : i.f (n+1) x.val = B.d n (n+1) b) :
    h.δ n (n+1) rfl (classOf e sq' n z) = classOf d sq (n+1) x := by
  refine h.δ_apply' n (n+1) rfl (classOf e sq' n z) (B.pOpcycles n b)
    ((cyclesIso d sq (n+1)).hom x) ?_ ?_
  · change opcyclesMap p n (B.pOpcycles n b) = (T).homologyι n (classOf e sq' n z)
    rw [classOf_ι, ← ConcreteCategory.comp_apply, p_opcyclesMap, ConcreteCategory.comp_apply, hb]
  · change cyclesMap i (n+1) ((cyclesIso d sq (n+1)).hom x) =
      B.opcyclesToCycles n (n+1) (B.pOpcycles n b)
    apply (ModuleCat.mono_iff_injective (B.iCycles (n+1))).mp inferInstance
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ← ConcreteCategory.comp_apply,
      cyclesIso_hom_i_assoc]
    conv_rhs => rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      pOpcycles_opcyclesToCycles_iCycles]
    exact hx

end CochainOf

end CatLib
