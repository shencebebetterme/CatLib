/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:05:31 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ComparisonDiagram
public import CatLib.CategoryTheory.Homological.Bar.YonedaLift

/-! # Factorized bar cocycles of allowable exact sequences (FGS §5.4)

Choosing the canonical bar lift at every splice gives a representative
which satisfies (73) on cochains. Other fillings give the same class.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u v
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] [Abelian C]
  {U : C ⥤ D} {W W' X X' Y Y' Z Z' : C} {m n : ℕ}
open Bar Augmented
variable {L : D ⥤ C} (a : L ⊣ U) [Preadditive D] [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (k : Type*) [CommRing k] [Linear k C]
local notation "R" => augmented (Adjunction.counit a)
local notation "res" => resolution a

theorem Augmented.changeDegree_val (P : Augmented C) (W : C) (e : m = n)
    (f : P.cocycles k W m) :
    (P.changeDegree k W e f).val = P.castTerm e.symm ≫ f.val := by
  subst n
  exact (id_comp _).symm

namespace ExtensionPath
local instance barAdditive : a.toComonad.toFunctor.Additive := by
  let := a.left_adjoint_additive
  exact inferInstanceAs (U ⋙ L).Additive

/-- Compute just the degree-one cocycles, then extend and compose. -/
def factorCycle : {Z : C} → {n : ℕ} → ExtensionPath U W Z n → (R Z).cocycles k W (n+1)
  | _, 0, .one S => S.seq.extensionCycle a k
  | Z, n+1, .snoc S T =>
    (R Z).changeDegree k W (Nat.one_add (n+1))
      ((yonedaLift a.toComonad 1 (T.seq.extensionCycle a k).val
        (T.seq.extensionCycle a k).property).product k (factorCycle S))

theorem classOf_factorCycle (S : ExtensionPath U W Z n) :
    (R Z).classOf k W (n+1) (S.factorCycle a k) = S.eta a k := by
  induction S with
  | one S => rfl
  | @snoc X Z n S T ih =>
    rw [factorCycle, changeDegree_class, eta]
    erw [← yoneda_classOf k (res Z) (res X) (T.seq.extensionCycle a k) (S.factorCycle a k)
      (yonedaLift a.toComonad 1 (T.seq.extensionCycle a k).val (T.seq.extensionCycle a k).property),
      ih]
    rfl

/-- The product representative is realized by a single diagram (15). -/
theorem comparison_factorCycle (S : ExtensionPath U W Z n) :
    S.Comparison k (P := R Z) (S.factorCycle a k) :=
  (S.bar_comparison_iff a k _).mpr (S.classOf_factorCycle a k).symm

omit [U.Faithful] [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] in
theorem factorCycle_snoc (S : ExtensionPath U W X n) (T : RelativeExtension U X Z) :
    ((S.snoc T).factorCycle a k).val = (-1 : ℤ)^(n+1) •
      (extendAt a.toComonad (n+1) 1 (T.seq.extensionCycle a k).val ≫ (S.factorCycle a k).val) := by
  rw [factorCycle, changeDegree_val]
  change _ ≫ liftMap a.toComonad 1 _ (n+1) ≫ _ = _
  rw [liftMap, Nat.mul_one, Preadditive.zsmul_comp, assoc, Preadditive.comp_zsmul]
  erw [castTerm_trans_assoc]
  simp only [castTerm, eqToHom_refl, id_comp]

end ExtensionPath

end CatLib
