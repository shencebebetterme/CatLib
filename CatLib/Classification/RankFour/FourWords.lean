/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:25:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ActionSchur
public import CatLib.FusionCategory.FusionChannels.ActionGenerators
public import CatLib.FusionCategory.FusionChannels.GeneratorFamily

/-! # Reconstruction from the four simple words 𝟙, A, A ⊗ Y and Y

The regular action is encoded by endofunctors. A comparison on the four
normal inputs determines a natural isomorphism. To extend the comparison
to tensor products it suffices to lift maps into AA, (AA)Y and YY and
to match one commutation isomorphism between AY and YA.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.FourWords
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


section
variable {k : Type*} [Field k]
open ActionComparison
variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D] {F : C ⥤ D}
    {A Y : C ⥤ C} {B V : D ⥤ D} {X : C} {X' : D}
local infixl:77 " ⊙ " => ActionComparison.step

/-- The four normal words in the order of the fusion table. -/
def words (A Y : C ⥤ C) (X : C) : Fin 4 → C :=
  ![X,A.obj X,Y.obj (A.obj X),Y.obj X]

variable (d : SchurGenerators k (Fin 4) C) (h : d.obj = words A Y X)
    [F.Additive] [F.Linear k] {U : C ⥤ C} {W : D ⥤ D}
    [U.Additive] [U.Linear k] [W.Additive] [W.Linear k]

include d h in
theorem extend_steps
    (x : X' ≅ F.obj X) (a : B.obj X' ≅ F.obj (A.obj X))
    (m : V.obj (B.obj X') ≅ F.obj (Y.obj (A.obj X))) (y : V.obj X' ≅ F.obj (Y.obj X))
    (x₁ : W.obj X' ≅ F.obj (U.obj X)) (a₁ : W.obj (B.obj X') ≅ F.obj (U.obj (A.obj X)))
    (m₁ : W.obj (V.obj (B.obj X')) ≅ F.obj (U.obj (Y.obj (A.obj X))))
    (y₁ : W.obj (V.obj X') ≅ F.obj (U.obj (Y.obj X))) :
    ∃ p : F ⋙ W ≅ U ⋙ F, x ⊙ p = x₁ ∧ a ⊙ p = a₁ ∧ m ⊙ p = m₁ ∧ y ⊙ p = y₁ := by
  let w : ∀ i, words B V X' i ≅ F.obj (words A Y X i)
    | 0 => x
    | 1 => a
    | 2 => m
    | 3 => y
  let v : ∀ i, W.obj (words B V X' i) ≅ F.obj (U.obj (words A Y X i))
    | 0 => x₁
    | 1 => a₁
    | 2 => m₁
    | 3 => y₁
  obtain ⟨p,t⟩ := d.intertwiner (F := F) (U := U) (V := W) h w v
  exact ⟨p,t 0,t 1,t 2,t 3⟩

end

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} {A Y : C} {B V : D}
open TensorLink ChannelComparison

/-- Normal forms evaluated in the monoidal category. -/
def normalWords (A Y : C) : Fin 4 → C := ![𝟙_ C,A,A ⊗ Y,Y]

/-- Compare the four normal words using only the two generator links. -/
def links (p : TensorLink F A B) (q : TensorLink F Y V) :
    ∀ i, TensorLink F (normalWords A Y i) (normalWords B V i)
  | 0 => TensorLink.unit F
  | 1 => p
  | 2 => p.mul q
  | 3 => q


/-- The regular action evaluates the same words on the unit. -/
def regular (A Y : C) : Fin 4 → C :=
  words (tensorRight A) (tensorRight Y) (𝟙_ C)

def regularIso (A Y : C) : ∀ i, regular A Y i ≅ normalWords A Y i
  | 0 => Iso.refl _
  | 1 => λ_ A
  | 2 => (λ_ A) ▷ᵢ Y
  | 3 => λ_ Y

def wordLabels [Abelian C] (w : Labels (normalWords A Y)) : Labels (regular A Y) where
  index := w.index
  iso i := regularIso A Y i ≪≫ w.iso i

set_option maxHeartbeats 2200000

/-- A finite product test, uniform in the two fusion polynomials. -/
theorem products {k : Type*} [Field k] [Preadditive C] [Preadditive D]
    [Linear k C] [Linear k D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear k C] [MonoidalLinear k D] [F.Additive] [F.Linear k]
    {p : TensorLink F A B} {q : TensorLink F Y V}
    (d : SchurGenerators k (Fin 4) C) (hd : d.obj = normalWords A Y)
    {e : A ⊗ Y ≅ Y ⊗ A} {e' : B ⊗ V ≅ V ⊗ B}
    (pass : (p.mul q).Pairs (q.mul p) e.hom e'.hom)
    (aa : Spanned (links p q) (p.mul p)) (aay : Spanned (links p q) ((p.mul p).mul q))
    (yy : Spanned (links p q) (q.mul q))
    (i j : Fin 4) : Spanned (links p q) ((links p q i).mul (links p q j)) := by
  let L := links p q
  have base := Spanned.generator d hd L
  have a : Spanned L p := base 1
  have ay : Spanned L (p.mul q) := base 2
  have y : Spanned L q := base 3
  have byA (i : Fin 4) : Spanned L (p.mul (L i)) := by
    fin_cases i
    · exact a.of_iso p.right_pair
    · exact aa
    · exact aay.iso (p.assoc_pair p q)
    · exact ay
  have byY (i : Fin 4) : Spanned L (q.mul (L i)) := by
    fin_cases i
    · exact y.of_iso q.right_pair
    · exact ay.iso pass
    · have ayy := (Spanned.mul_left d hd p yy byA).of_iso (p.assoc_pair q q)
      exact (ayy.iso (e := e ▷ᵢ Y) (e' := e' ▷ᵢ V) (pass.right q)).iso (q.assoc_pair p q)
    · exact yy
  fin_cases i
  · exact (base j).of_iso (L j).left_pair
  · exact byA j
  · exact (Spanned.mul_left d hd p (byY j) byA).of_iso (p.assoc_pair q (L j))
  · exact byY j

end CatLib.RankFour.FourWords
