/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:33:44 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneKernelCoend
public import CatLib.TensorCategory.Module.Hochschild
import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints

/-! # Tensor powers of the coend of a Deligne kernel (EGNO (7.81)–(7.82))

A map out of the nth tensor power is determined by its components on tuples
of matrix coefficients. Precisely the families dinatural in every variable
extend. The proof peels off one factor at a time, using tensor adjoints
to preserve the coend. No semisimplicity or choice of simple labels is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.Words

open CategoryTheory MonoidalCategory Limits Opposite
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l d w
variable {k : Type l} [Field k] {C E : Type*} {D : Type d} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E] [MonoidalCategory E]
  {T : DeligneTensorProduct.{v,max (v+1) l} k C D E} {V : Dᵒᵖ ⥤ C}
  {A : E} (h : T.HomKernel A V)
  {B : Type*} [Category.{w} B] (Z : B)

local notation "K" => fun Y : D => T.tensor.obj.obj (V.obj (op Y),Y)

/-- Unrestricted maps from tuples of diagonal exterior products. -/
def Family (T : DeligneTensorProduct.{v,max (v+1) l} k C D E) (V : Dᵒᵖ ⥤ C) :
    ℕ → (E ⥤ B) → Type (max d w)
  | 0, L => ULift.{d} (L.obj (𝟙_ E) ⟶ Z)
  | n+1, L => ∀ Y : D, Family T V n (tensorLeft (T.tensor.obj.obj (V.obj (op Y),Y)) ⋙ L)

variable {Z}

/-- Restriction along a transformation in the tensor-prefix functor. -/
def pre : (n : ℕ) → {L R : E ⥤ B} → (L ⟶ R) → Family Z T V n R → Family Z T V n L
  | 0, _, _, a, b => ⟨a.app _ ≫ b.down⟩
  | n+1, _, _, a, b => fun Y => pre n (Functor.whiskerLeft (tensorLeft (K Y)) a) (b Y)

/-- Evaluate on every tuple of matrix coefficients. -/
def restrict : (n : ℕ) → (L : E ⥤ B) → (L.obj (tensorPowerObject A n) ⟶ Z) → Family Z T V n L
  | 0, _, f => ⟨f⟩
  | n+1, L, f => fun Y => restrict n (tensorLeft (K Y) ⋙ L) (L.map (h.coefficient Y ▷ _) ≫ f)

private theorem pre_restrict (n : ℕ) {L R : E ⥤ B} (a : L ⟶ R) (f : R.obj (tensorPowerObject A n) ⟶ Z) :
    pre n a (restrict h n R f) = restrict h n L (a.app _ ≫ f) := by
  induction n generalizing L R with
  | zero => rfl
  | succ n ih =>
    funext Y
    change pre n _ (restrict h n _ _) = restrict h n _ _
    rw [ih]
    congr 1
    change a.app _ ≫ R.map (h.coefficient Y ▷ _) ≫ f = L.map _ ≫ a.app _ ≫ f
    rw [a.naturality_assoc]

/-- Dinaturality of all the matrix indices. -/
def Compatible : (n : ℕ) → {L : E ⥤ B} → Family Z T V n L → Prop
  | 0, _, _ => True
  | n+1, L, b => (∀ Y : D, Compatible n (b Y)) ∧
    ∀ {Y Y' : D} (g : Y' ⟶ Y),
      pre n (Functor.whiskerRight ((tensoringLeft E).map (T.tensor.obj.map (𝟙 _ ×ₘ g))) L) (b Y) =
        pre n (Functor.whiskerRight ((tensoringLeft E).map (T.tensor.obj.map (V.map g.op ×ₘ 𝟙 _))) L) (b Y')

theorem restrict_compatible (n : ℕ) (L : E ⥤ B) (f : L.obj (tensorPowerObject A n) ⟶ Z) :
    Compatible n (restrict h n L f) := by
  induction n generalizing L with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun Y => ih _ _, ?_⟩
    intro Y Y' g
    unfold restrict
    rw [pre_restrict,pre_restrict]
    congr 1
    change L.map (_ ▷ _) ≫ L.map (_ ▷ _) ≫ f = L.map (_ ▷ _) ≫ L.map (_ ▷ _) ≫ f
    simp only [← Category.assoc, ← L.map_comp, ← comp_whiskerRight,h.coefficient_natural g]

omit [MonoidalCategory E] in
private theorem map_desc {F : E ⥤ B} [F.IsLeftAdjoint]
    (b : ∀ Y, F.obj (K Y) ⟶ Z) (hb : ∀ {Y Y' : D} (g : Y' ⟶ Y),
      F.map (T.tensor.obj.map (𝟙 _ ×ₘ g)) ≫ b Y = F.map (T.tensor.obj.map (V.map g.op ×ₘ 𝟙 _)) ≫ b Y') :
    ∃! f : F.obj A ⟶ Z, ∀ Y, F.map (h.coefficient Y) ≫ f = b Y := by
  let a := Adjunction.ofIsLeftAdjoint F
  obtain ⟨f,hf,hu⟩ := DeligneTensorProduct.HomKernel.existsUnique_desc h (fun Y => a.homEquiv _ _ (b Y)) (by
    intro Y Y' g
    simpa only [a.homEquiv_naturality_left] using congrArg (a.homEquiv _ _) (hb g))
  have he (g : F.obj A ⟶ Z) : (∀ Y, F.map (h.coefficient Y) ≫ g = b Y) ↔
      ∀ Y, h.coefficient Y ≫ a.homEquiv _ _ g = a.homEquiv _ _ (b Y) := by
    simp only [← a.homEquiv_naturality_left,Equiv.apply_eq_iff_eq]
  refine ⟨(a.homEquiv _ _).symm f, (he _).mpr (by simpa using hf), ?_⟩
  exact fun g hg => (a.homEquiv _ _).eq_symm_apply.mpr (hu _ ((he _).mp hg))

variable [RigidCategory E]

/-- Every dinatural family on n-tuples extends uniquely to the tensor power. -/
theorem existsUnique_desc (n : ℕ) (L : E ⥤ B) [L.IsLeftAdjoint]
    (b : Family Z T V n L) (hb : Compatible n b) :
    ∃! f : L.obj (tensorPowerObject A n) ⟶ Z, restrict h n L f = b := by
  induction n generalizing L with
  | zero => exact ⟨b.down,rfl,fun _ hg => congrArg ULift.down hg⟩
  | succ n ih =>
    let e (Y : D) := ih (tensorLeft (K Y) ⋙ L) (b Y) (hb.1 Y)
    let f (Y : D) := (e Y).choose
    have fac (Y : D) : restrict h n _ (f Y) = b Y := (e Y).choose_spec.1
    let R := tensorRight (tensorPowerObject A n) ⋙ L
    have nat {Y Y' : D} (g : Y' ⟶ Y) :
        R.map (T.tensor.obj.map (𝟙 _ ×ₘ g)) ≫ f Y = R.map (T.tensor.obj.map (V.map g.op ×ₘ 𝟙 _)) ≫ f Y' := by
      let u := Functor.whiskerRight ((tensoringLeft E).map (T.tensor.obj.map (𝟙 (V.obj (op Y)) ×ₘ g))) L
      let w := Functor.whiskerRight ((tensoringLeft E).map (T.tensor.obj.map (V.map g.op ×ₘ 𝟙 Y'))) L
      have v := hb.2 g
      rw [← fac,← fac,pre_restrict,pre_restrict] at v
      apply (ih (tensorLeft (T.tensor.obj.obj (V.obj (op Y),Y')) ⋙ L) _
        (restrict_compatible h n _ (u.app _ ≫ f Y))).unique rfl
      exact v.symm
    obtain ⟨t, ht, hu⟩ := map_desc h (F := R) f nat
    refine ⟨t,?_,?_⟩
    · funext Y
      exact (congrArg (restrict h n (tensorLeft (K Y) ⋙ L)) (ht Y)).trans (fac Y)
    · intro q hq
      apply hu
      intro Y
      exact (e Y).choose_spec.2 _ (congrFun hq Y)

/-- The cochain space itself, without a chosen basis or a quotient by boundaries. -/
def equivalence (n : ℕ) (L : E ⥤ B) [L.IsLeftAdjoint] :
    (L.obj (tensorPowerObject A n) ⟶ Z) ≃ {b : Family Z T V n L // Compatible n b} :=
  Equiv.ofBijective (fun f => ⟨restrict h n L f,restrict_compatible h n L f⟩)
    ⟨fun f g e => (existsUnique_desc h n L _ (restrict_compatible h n L g)).unique (congrArg Subtype.val e) rfl,
      fun b => by obtain ⟨f,hf,_⟩ := existsUnique_desc h n L b.val b.property; exact ⟨f,Subtype.ext hf⟩⟩

end CatLib.InternalHochschild.Words
