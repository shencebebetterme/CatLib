/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:51:07 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ExtensionMaps

/-! # The class of an iterated allowable extension

Splicing along a common image is computed by Yoneda composition.
On a resolution, its effect is a string of connecting maps.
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
variable {P : Augmented C} (r : P.Resolves U)
local notation "Coh" => fun V i => HomologicalComplex.homology (P.complex k V) i

/-- The class of a nonempty extension before taking the quotient. -/
def eta : {Z : C} → {n : ℕ} → ExtensionPath U W Z n → H Z W (n+1)
  | _, 0, .one S => S.eta a k
  | Z, n+1, .snoc (X := X) S T =>
    regrade k (R Z) W (Nat.one_add (n+1)) (yoneda k (res Z) (res X) (T.eta a k) (eta S))

/-- Let a chain act on a class in arbitrary nonnegative degree. -/
def act (S : ExtensionPath U W Z n) (m : ℕ) : Coh Z m →ₗ[k] Coh W (m+(n+1)) :=
  (yonedaLinear k r (res Z) W m (n+1)).flip (S.eta a k)

theorem act_one (S : RelativeExtension U W Z) (m : ℕ) (x : Coh Z m) :
    (one S).act a k r m x = S.seq.postConnect a k r m x := rfl

theorem act_snoc (S : ExtensionPath U W X n) (T : RelativeExtension U X Z)
    (m : ℕ) (x : Coh Z m) :
    (S.snoc T).act a k r m x =
      regrade k P W ((Nat.add_assoc m 1 (n+1)).trans (congrArg (m+·) (Nat.one_add (n+1))))
        (S.act a k r (m+1) (T.seq.postConnect a k r m x)) := by
  change yoneda k r (res Z) x ((S.snoc T).eta a k) =
    regrade k P W _ (yoneda k r (res X) (yoneda k r (res Z) x (T.eta a k)) (S.eta a k))
  rw [eta, yoneda_regrade, ← yoneda_assoc, regrade_trans]

theorem post_regrade (u : m = n) (f : W ⟶ W') (x : Coh W m) :
    P.postClass k f n (regrade k P W u x) =
      regrade k P W' u (P.postClass k f m x) := by
  subst n
  rfl

theorem act_natural {S : ExtensionPath U W Z n} {T : ExtensionPath U W' Z' n}
    {f : W ⟶ W'} {g : Z ⟶ Z'} (d : Maps f S T g) (m : ℕ) (x : Coh Z m) :
    P.postClass k f (m+(n+1)) (S.act a k r m x) =
      T.act a k r m (P.postClass k g m x) := by
  induction d generalizing m with
  | one d => exact RelativeExtension.post_naturality a k r m d x
  | snoc l d ih =>
    rw [act_snoc, act_snoc, post_regrade, ih, RelativeExtension.post_naturality a k r _ d]

theorem act_id (S : ExtensionPath U W Z n) :
    regrade k (R Z) W (Nat.zero_add (n+1)) (S.act a k (res Z) 0 (identityClass k (R Z))) =
      S.eta a k := identity_yoneda k (res Z) (S.eta a k)

theorem eta_eq {S T : ExtensionPath U W Z n} (d : Step S T) : S.eta a k = T.eta a k := by
  have e := act_natural a k (res Z) d 0 (identityClass k (R Z))
  rw [postClass_id, postClass_id, LinearMap.id_apply, LinearMap.id_apply] at e
  rw [← S.act_id a k, ← T.act_id a k, e]

end ExtensionPath

end CatLib
