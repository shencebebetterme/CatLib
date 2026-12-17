/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:48:31 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Tensoring with the value on a projective generator

EGNO 1.8.10 uses a finite free presentation. We first give the proof with a
projective generator P in place of the regular module. The pairing is indexed
by maps P ⟶ X. For a left module X these maps are precisely the elements of X.

The tensor product is characterized by its balanced universal property. This
avoids a choice of cokernel and makes independence of the presentation explicit.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory Limits
open Preadditive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (P : C) (F : C ⥤ D) [F.Additive]

/-- Every object is a quotient of a finite direct sum of copies of P. -/
def GeneratesByFiniteSums : Prop :=
  ∀ X : C, ∃ (n : ℕ) (p : (⨁ fun _ : Fin n => P) ⟶ X), Epi p

/-- The family of tensor products of V with Hom(P, X) over the endomorphisms
of P, functorial in X. A map out of F(X) amounts to an additive family of maps
out of V respecting the balancing relation. -/
structure TensorPresentation where
  /-- The coefficient object. -/
  V : D
  /-- Endomorphisms of P act on the coefficient object. -/
  action : End P →+* End V
  /-- In modules, this sends x to the map v ↦ v ⊗ x. -/
  pair : ∀ X : C, (P ⟶ X) →+ (V ⟶ F.obj X)
  balance : ∀ (X : C) (a : P ⟶ P) (x : P ⟶ X),
    pair X (a ≫ x) = (action (.of a)).asHom ≫ pair X x
  naturality : ∀ {X Y : C} (x : P ⟶ X) (f : X ⟶ Y), pair Y (x ≫ f) = pair X x ≫ F.map f
  universal : ∀ {X : C} {Y : D} (b : (P ⟶ X) →+ (V ⟶ Y)),
    (∀ (a : P ⟶ P) (x : P ⟶ X), b (a ≫ x) = (action (.of a)).asHom ≫ b x) →
      ∃! g : F.obj X ⟶ Y, ∀ x, pair X x ≫ g = b x

namespace TensorPresentation
open FiniteRightAdjoint

/-- A right exact functor applied to a finite generating family gives a
jointly epic family, so testing the maps out of F(X) on P suffices. -/
theorem hom_ext_of_generates [PreservesFiniteColimits F] (gen : GeneratesByFiniteSums P)
    {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (h : ∀ x : P ⟶ X, F.map x ≫ f = F.map x ≫ g) : f = g := by
  obtain ⟨n, p, epi⟩ := gen X
  apply (cancel_epi (F.map p)).mp
  apply mapBiproduct_ext F (fun _ : Fin n => P)
  intro i
  simpa only [Functor.map_comp, Category.assoc] using h (biproduct.ι (fun _ : Fin n => P) i ≫ p)

/-- On a free presentation the images of the generators determine the map.
Balancing gives the required formula for all linear combinations. -/
private theorem free_desc {X : C} {Y : D} {n : ℕ}
    (p : (⨁ fun _ : Fin n => P) ⟶ X) (b : (P ⟶ X) →+ (F.obj P ⟶ Y))
    (hb : ∀ (a : P ⟶ P) (x : P ⟶ X), b (a ≫ x) = F.map a ≫ b x) :
    ∃ t : F.obj (⨁ fun _ : Fin n => P) ⟶ Y, ∀ u : P ⟶ (⨁ fun _ : Fin n => P),
      F.map u ≫ t = b (u ≫ p) := by
  let V (_ : Fin n) := P
  let t := descMap F V (fun i => b (biproduct.ι V i ≫ p))
  refine ⟨t, fun u => ?_⟩
  have hu : u = ∑ i, (u ≫ biproduct.π V i) ≫ biproduct.ι V i := by
    simp only [Category.assoc, ← comp_sum, biproduct.total]
    exact (Category.comp_id u).symm
  rw [hu, F.map_sum, sum_comp, sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Functor.map_comp, Category.assoc, ι_descMap, Category.assoc, hb]

/-- Descend the free formula along a presentation. The relations are
annihilated because their composites with the quotient map are zero. -/
theorem existsUnique_desc [Projective P] [PreservesFiniteColimits F]
    (gen : GeneratesByFiniteSums P) {X : C} {Y : D} (b : (P ⟶ X) →+ (F.obj P ⟶ Y))
    (hb : ∀ (a : P ⟶ P) (x : P ⟶ X), b (a ≫ x) = F.map a ≫ b x) :
    ∃! g : F.obj X ⟶ Y, ∀ x, F.map x ≫ g = b x := by
  obtain ⟨n, p, epi⟩ := gen X
  obtain ⟨t, ht⟩ := free_desc P F p b hb
  have zero : F.map (kernel.ι p) ≫ t = 0 := by
    apply hom_ext_of_generates P F gen
    intro x
    rw [← Functor.map_comp_assoc, ht, Category.assoc, kernel.condition, comp_zero, map_zero, comp_zero]
  let S := ShortComplex.mk _ _ (kernel.condition p)
  have ex : S.ShortExact := { exact := ShortComplex.exact_kernel p }
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _ ex.gIsCokernel F) t zero
  change F.map p ≫ g = t at hg
  have fac (x : P ⟶ X) : F.map x ≫ g = b x := by
    obtain ⟨y, rfl⟩ := Projective.factors x p
    rw [Functor.map_comp, Category.assoc, hg, ht]
  exact ⟨g, fac, fun g' h => hom_ext_of_generates P F gen (fun x => (h x).trans (fac x).symm)⟩

/-- The canonical action on F(P). -/
def mapAction : End P →+* End (F.obj P) where
  toFun a := .of (F.map a.asHom)
  map_zero' := End.ext (F.map_zero _ _)
  map_add' _ _ := End.ext F.map_add
  map_one' := End.ext (F.map_id _)
  map_mul' _ _ := End.ext (F.map_comp _ _)

/-- The tensor presentation of a right exact additive functor. -/
def ofRightExact [Projective P] [PreservesFiniteColimits F]
    (gen : GeneratesByFiniteSums P) : TensorPresentation P F where
  V := F.obj P
  action := mapAction P F
  pair _ := F.mapAddHom
  balance _ a x := F.map_comp a x
  naturality x f := F.map_comp x f
  universal b hb := existsUnique_desc P F gen b hb

variable {P F} (T : TensorPresentation P F)

omit [F.Additive] in
/-- Maps out of a tensor product are determined on pure tensors. -/
theorem hom_ext {X : C} {Y : D} {f g : F.obj X ⟶ Y}
    (h : ∀ x, T.pair X x ≫ f = T.pair X x ≫ g) : f = g := by
  let b := (rightComp T.V g).comp (T.pair X)
  have hb (a : P ⟶ P) (x : P ⟶ X) :
      b (a ≫ x) = (T.action (.of a)).asHom ≫ b x := by
    change T.pair X (a ≫ x) ≫ g = _ ≫ T.pair X x ≫ g
    rw [T.balance, Category.assoc]
  exact (T.universal b hb).unique h (fun _ => rfl)

omit [F.Additive] in
include T in
/-- Tensoring preserves epimorphisms since a map from P lifts through an epi. -/
theorem map_epi [Projective P] {X Z : C} (p : X ⟶ Z) [Epi p] : Epi (F.map p) := by
  constructor
  intro Y f g eq
  apply T.hom_ext
  intro x
  obtain ⟨y, rfl⟩ := Projective.factors x p
  rw [T.naturality, Category.assoc, eq, Category.assoc]

omit [F.Additive] in
include T in
/-- A balanced map killing the relations descends uniquely. Two lifts differ
by a map factoring through the kernel, so the descended pairing is well defined. -/
theorem desc_of_shortExact [Projective P] (S : ShortComplex C) (ex : S.ShortExact)
    {Y : D} (f : F.obj S.X₂ ⟶ Y) (z : F.map S.f ≫ f = 0) :
    ∃ g : F.obj S.X₃ ⟶ Y, F.map S.g ≫ g = f := by
  have := ex.epi_g
  let a := (rightComp T.V f).comp (T.pair S.X₂)
  have agree (u v : P ⟶ S.X₂) (eq : u ≫ S.g = v ≫ S.g) : a u = a v := by
    have hz : (u - v) ≫ S.g = 0 := by rw [sub_comp, eq, sub_self]
    have fac := ex.exact.liftFromProjective_comp (u - v) hz
    rw [← sub_eq_zero, ← map_sub, ← fac]
    change T.pair S.X₂ (_ ≫ S.f) ≫ f = 0
    rw [T.naturality, Category.assoc, z, comp_zero]
  let b (x : P ⟶ S.X₃) := a (Projective.factorThru x S.g)
  have val (x : P ⟶ S.X₃) (u : P ⟶ S.X₂) (eq : u ≫ S.g = x) : b x = a u :=
    agree _ _ ((Projective.factorThru_comp x S.g).trans eq.symm)
  let β : (P ⟶ S.X₃) →+ (T.V ⟶ Y) := AddMonoidHom.mk' b fun x y => by
    unfold b
    rw [← map_add]
    apply agree
    rw [add_comp, Projective.factorThru_comp, Projective.factorThru_comp,
      Projective.factorThru_comp]
  have bal (r : P ⟶ P) (x : P ⟶ S.X₃) :
      β (r ≫ x) = (T.action (.of r)).asHom ≫ β x := by
    change b (r ≫ x) = _ ≫ b x
    rw [val (r ≫ x) (r ≫ Projective.factorThru x S.g) (by simp)]
    change T.pair S.X₂ (r ≫ Projective.factorThru x S.g) ≫ f =
      _ ≫ T.pair S.X₂ (Projective.factorThru x S.g) ≫ f
    rw [T.balance, Category.assoc]
  obtain ⟨g, hg, _⟩ := T.universal β bal
  refine ⟨g, T.hom_ext fun x => ?_⟩
  rw [← Category.assoc, ← T.naturality, hg]
  exact val _ x rfl

include T in
/-- The balanced universal property implies right exactness. -/
theorem rightExact [Projective P] : PreservesFiniteColimits F := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
  intro S ex
  have := ex.epi_g
  have : Epi (F.map S.g) := T.map_epi S.g
  apply (S.map F).exact_and_epi_g_iff_g_is_cokernel.mpr
  refine ⟨CokernelCofork.IsColimit.ofπ' (F.map S.g) (S.map F).zero ?_⟩
  intro Y f hf
  exact (T.desc_of_shortExact S ex f hf).choose_spec |> fun h => ⟨_, h⟩

/-- Eilenberg–Watts for a projective generator with finite presentations. -/
theorem nonempty_iff [Projective P] (gen : GeneratesByFiniteSums P) :
    Nonempty (TensorPresentation P F) ↔ PreservesFiniteColimits F := by
  exact ⟨fun ⟨t⟩ => t.rightExact, fun _ => ⟨ofRightExact P F gen⟩⟩

end TensorPresentation
end CatLib
