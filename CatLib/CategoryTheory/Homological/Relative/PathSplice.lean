/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:52:58 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.YonedaEquiv

/-! # Splicing Yoneda extensions

Concatenation of strings descends to the quotient by zigzags and
recovers the bilinear Yoneda product on relative Ext.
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
local notation "H" => fun V N i => CatLib.Bar.relativeExt a V k N i
local notation "pc" => precompClass (Adjunction.counit a) k

namespace ExtensionPath

/-- Join two strings at the shared image object `X`. -/
def splice (S : ExtensionPath U W X n) :
    {Z : C} → {m : ℕ} → ExtensionPath U X Z m → ExtensionPath U W Z (n+1+m)
  | _, _, .one A => S.snoc A
  | _, _, .snoc T A => (splice S T).snoc A

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
theorem Maps.splice {S : ExtensionPath U W X n} {S' : ExtensionPath U W' X' n}
    {T : ExtensionPath U X Z m} {T' : ExtensionPath U X' Z' m}
    {f : W ⟶ W'} {u : X ⟶ X'} {g : Z ⟶ Z'}
    (s : Maps f S S' u) (t : Maps u T T' g) :
    Maps f (S.splice T) (S'.splice T') g := by
  induction t with
  | one d => exact .snoc s d
  | snoc _ d ih => exact .snoc ih d

theorem regrade_left {b : ℕ} (h : m = b) (x : H Z X m) (y : H X W n) :
    yoneda k (res Z) (res X) (regrade k (R Z) X h x) y =
      regrade k (R Z) W (congrArg (· + n) h) (yoneda k (res Z) (res X) x y) := by
  subst b
  rfl

theorem eta_splice (S : ExtensionPath U W X n) (T : ExtensionPath U X Z m) :
    (S.splice T).eta a k =
      regrade k (R Z) W (Nat.add_comm (m+1) (n+1))
        (yoneda k (res Z) (res X) (T.eta a k) (S.eta a k)) := by
  induction T with
  | one A => rfl
  | @snoc Y Z l T A ih =>
    have e₁ := yoneda_regrade k (res Z) (res Y) (A.eta a k)
      (yoneda k (res Y) (res X) (T.eta a k) (S.eta a k)) (Nat.add_comm (l+1) (n+1))
    have e₂ := regrade_left a k (Nat.one_add (l+1))
      (yoneda k (res Z) (res Y) (A.eta a k) (T.eta a k)) (S.eta a k)
    have e₃ := yoneda_assoc k (res Z) (res Y) (res X)
      (A.eta a k) (T.eta a k) (S.eta a k)
    rw [splice, eta, eta, ih, e₁, e₂, ← e₃, regrade_trans, regrade_trans]
    exact regrade_trans k _ _ _

end ExtensionPath

namespace YonedaExtSucc

def splice : YonedaExtSucc U X W n → YonedaExtSucc U Z X m → YonedaExtSucc U Z W (n+1+m) :=
  Quot.map₂ (fun S T => S.splice T)
    (fun S _ _ d => ExtensionPath.Maps.splice S.maps_id d)
    (fun _ _ T d => ExtensionPath.Maps.splice d T.maps_id)

theorem etaEquiv_splice (S : YonedaExtSucc U X W n) (T : YonedaExtSucc U Z X m) :
    etaEquiv a k Z W (n+1+m) (splice S T) =
      regrade k (R Z) W (Nat.add_comm (m+1) (n+1))
        (yoneda k (res Z) (res X) (etaEquiv a k Z X m T) (etaEquiv a k X W n S)) := by
  obtain ⟨S⟩ := S
  obtain ⟨T⟩ := T
  exact S.eta_splice a k T

end YonedaExtSucc

end CatLib
