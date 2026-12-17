/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:26:52 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RecognizeEquivalence
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.CategoryTheory.LinearAdjunction
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import Mathlib.Data.Set.Card

/-! # Recognizing a quotient by its two summands

A linear tensor functor with faithful right adjoint whose composite
has the form `X ↦ X ⊕ (X ⊗ b)` for an involution of pivotal dimension
`-1` identifies precisely the two simples in each orbit. If the source
pivot is spherical, the source is the sphericalization of the target.
No choice of central lift for the involution is needed. -/

@[expose] public section
noncomputable section
namespace CatLib.NegativeFiber

open CategoryTheory MonoidalCategory Limits FusionCenter BalancedCover IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {T : Type 1} [Category.{0} T] [FusionCategory ℂ T]

section
variable (p : PivotalStructure T) (b : T) (e : b ⊗ b ≅ 𝟙_ T)
  (neg : pivotalDimension ℂ p b = -1)

include e in
theorem simple_tensor (X : T) [Simple X] : Simple (X ⊗ b) := by
  let := (show IsTensorInvertible b from ⟨b, ⟨e⟩, ⟨e⟩⟩).isEquivalence_tensorRight
  exact simple_obj (tensorRight b) X

include neg in
theorem no_fixed (X : T) [Simple X] : ¬ Nonempty (X ≅ X ⊗ b) := by
  rintro ⟨f⟩
  have h : pivotalDimension ℂ p X = pivotalDimension ℂ p (X ⊗ b) :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := T)).symm (pivotalDimension_iso p f)
  rw [pivotalDimension_tensor, neg, mul_neg_one] at h
  have hn : pivotalDimension ℂ p X ≠ 0 :=
    simple_quantumDimension_ne_zero (X := X) ℂ (p.iso.app X)
  exact hn (by linear_combination h / 2)

end

def biprodEquiv (X Y Z : T) :
    (X ⟶ Y ⊞ Z) ≃ₗ[ℂ] (X ⟶ Y) × (X ⟶ Z) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun q := biprod.lift q.1 q.2
  left_inv f := by ext <;> simp
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' a f := by simp

variable {E : Type 1} [Category.{0} E] [FusionCategory ℂ E]
    {F : T ⥤ E} [F.Additive] [F.Linear ℂ] {U : E ⥤ T}
    (a : F ⊣ U) (p : PivotalStructure T) (b : T) (neg : pivotalDimension ℂ p b = -1)
    (e : b ⊗ b ≅ 𝟙_ T) (split : ∀ X, U.obj (F.obj X) ≅ X ⊞ (X ⊗ b))

/-- Intertwiners of induced objects have the ordinary and sign-translated channels. -/
def freeHom (X Y : T) :
    (F.obj X ⟶ F.obj Y) ≃ₗ[ℂ] (X ⟶ Y) × (X ⟶ Y ⊗ b) :=
  (LinearAdjunction.homEquiv ℂ a X (F.obj Y)).symm.trans
    ((Linear.homCongr ℂ (Iso.refl X) (split Y)).trans (biprodEquiv _ _ _))

include a neg e split

/-- The induction functor preserves simplicity. -/
theorem simple (X : T) [Simple X] : Simple (F.obj X) := by
  let := simple_tensor b e X
  apply (IsMultifusionCategory.semisimple (k := ℂ) _).simple_of_end_finrank_one ℂ
  rw [(freeHom a b split X X).finrank_eq, Module.finrank_prod,
    finrank_endomorphism_simple_eq_one, finrank_hom_simple_simple_eq_zero_of_not_iso ℂ
      (fun f => no_fixed p b neg X ⟨f⟩), add_zero]

/-- Induction identifies precisely the two simples in a sign orbit. -/
theorem iso_iff (X Y : T) [Simple X] [Simple Y] :
    Nonempty (F.obj X ≅ F.obj Y) ↔ Nonempty (X ≅ Y) ∨ Nonempty (X ≅ Y ⊗ b) := by
  let := simple a p b neg e split X
  let := simple a p b neg e split Y
  let := simple_tensor b e Y
  let L := freeHom a b split X Y
  constructor
  · rintro ⟨f⟩
    have hz : L f.hom ≠ 0 := by
      intro hz
      have h0 := L.injective (hz.trans (map_zero L).symm)
      exact id_nonzero _ (by rw [← f.hom_inv_id, h0, zero_comp])
    by_cases h : (L f.hom).1 = 0
    · have h' : (L f.hom).2 ≠ 0 := fun z => hz (Prod.ext h z)
      let := isIso_of_hom_simple h'
      exact Or.inr ⟨asIso (L f.hom).2⟩
    · let := isIso_of_hom_simple h
      exact Or.inl ⟨asIso (L f.hom).1⟩
  · rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    · exact ⟨F.mapIso f⟩
    · have hz : L.symm (0, f.hom) ≠ 0 := by
        intro z
        have h0 := congrArg Prod.snd (L.symm.injective (z.trans (map_zero L.symm).symm))
        exact id_nonzero X (by rw [← f.hom_inv_id, show f.hom = 0 from h0, zero_comp])
      let := isIso_of_hom_simple hz
      exact ⟨asIso (L.symm (0, f.hom))⟩

/-- The sign becomes the unit in the quotient. -/
def signIso [F.Monoidal] : F.obj b ≅ 𝟙_ E := by
  let : Simple (𝟙_ T) := FusionCategory.simpleUnit ℂ
  let : Simple b := (show IsTensorInvertible b from ⟨b, ⟨e⟩, ⟨e⟩⟩).simple
  exact ((iso_iff a p b neg e split b (𝟙_ T)).mpr (Or.inr ⟨(λ_ b).symm⟩)).some ≪≫
    (Functor.Monoidal.εIso (F)).symm

variable [U.Faithful]

/-- Every simple of the quotient is induced by a simple of the base. -/
theorem surjective (Y : E) [Simple Y] :
    ∃ X : T, Simple X ∧ Nonempty (F.obj X ≅ Y) := by
  have hn : ¬ IsZero (U.obj Y) := by
    intro hz
    exact id_nonzero Y (U.map_injective (hz.eq_of_src _ _))
  obtain ⟨X,s,i,hi⟩ := (LocallyFinite.finite_length (k := ℂ) (U.obj Y)).exists_simple_mono hn
  have nz : i ≠ 0 := by
    intro h
    exact id_nonzero X ((cancel_mono i).mp (by rw [h]; simp))
  let := simple a p b neg e split X
  let L := LinearAdjunction.homEquiv ℂ a X Y
  have nz' : L i ≠ 0 := fun z => nz (L.injective (z.trans (map_zero L).symm))
  let := isIso_of_hom_simple nz'
  exact ⟨X, s, ⟨asIso (L i)⟩⟩

/-- The two-to-one projection on simple classes. -/
def simpleMap (i : SimpleClass T) : SimpleClass E :=
  let := simple a p b neg e split i.rep
  SimpleClass.of (F.obj i.rep)

theorem fiber_card (i : SimpleClass E) :
    Nat.card {j : SimpleClass T // simpleMap a p b neg e split j = i} = 2 := by
  obtain ⟨X,s,⟨t⟩⟩ := surjective a p b neg e split i.rep
  let := simple_tensor b e X
  let := simple a p b neg e split X
  have eq : i = SimpleClass.of (F.obj X) := i.of_rep.symm.trans
    (SimpleClass.of_eq_iff.mpr ⟨t.symm⟩)
  have h : {j : SimpleClass T | simpleMap a p b neg e split j = i} =
      {SimpleClass.of X, SimpleClass.of (X ⊗ b)} := by
    ext j
    let := simple a p b neg e split j.rep
    change SimpleClass.of (F.obj j.rep) = i ↔ j = SimpleClass.of X ∨
      j = SimpleClass.of (X ⊗ b)
    rw [eq, SimpleClass.of_eq_iff, iso_iff a p b neg e split]
    simp only [← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  have ne : SimpleClass.of X ≠ SimpleClass.of (X ⊗ b) :=
    fun e' => no_fixed p b neg X (SimpleClass.of_eq_iff.mp e')
  change Nat.card ↥{j : SimpleClass T | simpleMap a p b neg e split j = i} = 2
  rw [h, Nat.card_coe_set_eq]
  exact Set.ncard_pair ne

/-- The rank of a negative sign quotient is half the original rank. -/
theorem rank : Nat.card (SimpleClass T) = 2 * Nat.card (SimpleClass E) := by
  let := SimpleClass.fintype ℂ T
  let := SimpleClass.fintype ℂ E
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (simpleMap a p b neg e split)), Nat.card_sigma]
  simp [fiber_card, mul_comm]

omit a neg e split in
/-- The categorical recognition theorem for an adjunction with two summands. -/
theorem exists_equivalence [F.Monoidal] [Fintype (SimpleClass E)] (a : F ⊣ U)
    (p : PivotalStructure T) (hs : p.IsSpherical) (b : T)
    (neg : pivotalDimension ℂ p b = -1) (sq : b ⊗ b ≅ 𝟙_ T)
    (split : ∀ X, U.obj (F.obj X) ≅ X ⊞ (X ⊗ b)) :
    ∃ L : T ⥤ Cover E, L.Additive ∧ L.Linear ℂ ∧ L.IsEquivalence ∧
      Nonempty (L.obj b ≅ signObject E) ∧ ∃ _ : L.Monoidal, ∀ X,
        L.map (p.iso.hom.app X) ≫ (Frobenius.PivotalTransport.doubleComparison L X).hom =
          (coverPivotal E).iso.hom.app (L.obj X) := by
  let sim : ∀ X, Simple X → Simple (F.obj X) := fun X _ => simple a p b neg sq split X
  let eb := signIso a p b neg sq split
  refine ⟨recognize F p hs sim, inferInstance, inferInstance, ?_,
    ⟨recognize_sign F p hs sim b neg eb⟩, inferInstance, recognize_pivotal F p hs sim⟩
  exact recognize_isEquivalence F p hs sim b neg eb sq
    (fun Y _ => surjective a p b neg sq split Y)
    (fun X Y _ _ => (iso_iff a p b neg sq split X Y).mp)

end CatLib.NegativeFiber
