/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:56:07 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.SumExtension
public import CatLib.CategoryTheory.Homological.Relative.YonedaEquiv

/-! # Diagrams computing Baer sums

First take a direct sum of extensions, then change its endpoints
along the diagonal and the codiagonal.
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
attribute [local instance] Abelian.hasFiniteBiproducts
namespace ExtensionPath

omit [Preadditive D] [U.Additive] [U.Faithful] [U.PreservesMonomorphisms]
  [U.PreservesEpimorphisms] in
theorem Maps.comp {S : ExtensionPath U W X n} {T : ExtensionPath U W' X' n}
    {R' : ExtensionPath U Y Z n} {f : W ⟶ W'} {g : X ⟶ X'} {c : W' ⟶ Y} {d : X' ⟶ Z}
    (u : Maps f S T g) (v : Maps c T R' d) : Maps (f ≫ c) S R' (g ≫ d) := by
  induction u generalizing Z with
  | one u =>
    cases v with
    | one v => exact .one (RelativeExtension.Maps.comp u v)
  | snoc u h ih =>
    cases v with
    | snoc v i => exact .snoc (ih v) (RelativeExtension.Maps.comp h i)

omit [U.Faithful] [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] in
theorem exists_sum (S : ExtensionPath U W Z n) (T : ExtensionPath U W' Z' n) :
    ∃ B : ExtensionPath U (W ⊞ W') (Z ⊞ Z') n, Maps biprod.fst B S biprod.fst ∧
      Maps biprod.snd B T biprod.snd := by
  induction S generalizing Z' with
  | one S =>
    cases T with
    | one T => exact ⟨.one (S.sum T), .one (S.sum_fst T), .one (S.sum_snd T)⟩
  | snoc S A ih =>
    cases T with
    | snoc T B =>
      obtain ⟨J, h, e⟩ := ih T
      exact ⟨J.snoc (A.sum B), .snoc h (A.sum_fst B), .snoc e (A.sum_snd B)⟩

include a k in
theorem push (S : ExtensionPath U W Z n) (f : W ⟶ W') :
    ∃ T : ExtensionPath U W' Z n, Maps f S T (𝟙 _) := by
  induction S with
  | one S =>
    obtain ⟨T, h⟩ := S.push a k f
    exact ⟨.one T, .one h⟩
  | snoc S A ih =>
    obtain ⟨T, h⟩ := ih
    exact ⟨T.snoc A, .snoc h A.maps_id⟩

include a k in
/-- Pull back the sum at the diagonal. The resulting projections
have identical right endpoints. -/
theorem joint (S T : ExtensionPath U W Z n) :
    ∃ B : ExtensionPath U (W ⊞ W) Z n, Maps biprod.fst B S (𝟙 _) ∧ Maps biprod.snd B T (𝟙 _) := by
  obtain ⟨J, f, g⟩ := S.exists_sum T
  obtain ⟨B, h⟩ := J.pull a k (biprod.lift (𝟙 Z) (𝟙 Z))
  exact ⟨B, by simpa using h.comp f, by simpa using h.comp g⟩

/-- The three comparison maps of a Baer sum. -/
def Baer (S T A : ExtensionPath U W Z n) : Prop :=
  ∃ B : ExtensionPath U (W ⊞ W) Z n, Maps biprod.fst B S (𝟙 _) ∧
    Maps biprod.snd B T (𝟙 _) ∧ Maps (biprod.fst + biprod.snd) B A (𝟙 _)

include a k in
theorem exists_baer (S T : ExtensionPath U W Z n) : ∃ A, Baer S T A := by
  obtain ⟨B, f, g⟩ := S.joint a k T
  obtain ⟨A, h⟩ := B.push a k ((biprod.fst : W ⊞ W ⟶ W) + biprod.snd)
  exact ⟨A, B, f, g, h⟩

end ExtensionPath

end CatLib
