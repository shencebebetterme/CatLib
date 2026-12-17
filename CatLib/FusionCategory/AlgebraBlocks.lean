/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:43:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConnectedQuotient
public import CatLib.TensorCategory.Module.ModuleSemisimplicity

/-! # Multiplication on a finite direct sum of objects

A family of morphisms `V i ⊗ V j ⟶ V k` gives a multiplication. The
associativity equations are equalities of morphisms on each triple,
summed over the intermediate label. The inclusions and projections in
a decomposition may be rescaled independently. This also describes the
change of basis on all products.
-/

@[expose] public section
noncomputable section
namespace CatLib.AlgebraBlocks
open CategoryTheory MonoidalCategory MonoidalPreadditive Limits MonObj
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    {ι : Type*} [Fintype ι] {V : ι → C} {A B : C}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A specified direct sum presentation. -/
structure Frame (V : ι → C) (A : C) where
  inc : ∀ i, V i ⟶ A
  proj : ∀ i, A ⟶ V i
  same : ∀ i, inc i ≫ proj i = 𝟙 _
  diff : ∀ {i j}, i ≠ j → inc i ≫ proj j = 0
  total : ∑ i, proj i ≫ inc i = 𝟙 A

/-- The blocks of a product. -/
abbrev Table (V : ι → C) := ∀ i j k, V i ⊗ V j ⟶ V k

/-- Associativity on the block with inputs `i,j,k` and output `l`. -/
def Equation (x : Table V) (i j k l : ι) : Prop :=
  ∑ u, x i j u ▷ V k ≫ x u k l =
    (α_ (V i) (V j) (V k)).hom ≫ ∑ u, V i ◁ x j k u ≫ x i u l

namespace Frame

def ofIso (e : A ≅ ⨁ V) : Frame V A where
  inc i := biproduct.ι V i ≫ e.inv
  proj i := e.hom ≫ biproduct.π V i
  same i := by simp
  diff := by intro i j h; simp [h]
  total := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc _ _ e.inv, ← Preadditive.sum_comp, biproduct.total,
      Category.id_comp, Iso.hom_inv_id]

variable (F : Frame V A) (G : Frame V B)

omit [MonoidalCategory C] in
theorem map_ext (D : C ⥤ C) [D.Additive] {Y : C} {f g : D.obj A ⟶ Y}
    (h : ∀ i, D.map (F.inc i) ≫ f = D.map (F.inc i) ≫ g) : f = g := by
  have t := congrArg D.map F.total
  simp only [D.map_sum, D.map_comp, D.map_id] at t
  rw [← Category.id_comp f, ← Category.id_comp g, ← t, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h]

omit [MonoidalCategory C] in
theorem ext_from {Y : C} {f g : A ⟶ Y} (h : ∀ i, F.inc i ≫ f = F.inc i ≫ g) :
    f = g := F.map_ext (𝟭 C) h

omit [MonoidalCategory C] in
theorem ext_to {Y : C} {f g : Y ⟶ A} (h : ∀ i, f ≫ F.proj i = g ≫ F.proj i) :
    f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← F.total,
    Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Category.assoc, ← Category.assoc g, h]

def desc {Y : C} (f : ∀ i, V i ⟶ Y) : A ⟶ Y := ∑ i, F.proj i ≫ f i

omit [MonoidalCategory C] in
@[reassoc (attr := simp)]
theorem inc_desc {Y : C} (f : ∀ i, V i ⟶ Y) (i : ι) : F.inc i ≫ F.desc f = f i := by
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← Category.assoc, F.same, Category.id_comp]
  · intro j _ ne
    rw [← Category.assoc, F.diff ne.symm, zero_comp]
  · simp

def change : A ≅ B where
  hom := F.desc G.inc
  inv := G.desc F.inc
  hom_inv_id := F.ext_from fun i => by simp
  inv_hom_id := G.ext_from fun i => by simp

omit [MonoidalCategory C] in
@[reassoc (attr := simp)]
theorem inc_change (i : ι) : F.inc i ≫ (F.change G).hom = G.inc i := F.inc_desc G.inc i

variable [MonoidalPreadditive C]

theorem tensor_ext {Y : C} {f g : A ⊗ A ⟶ Y}
    (h : ∀ i j, (F.inc i ⊗ₘ F.inc j) ≫ f = (F.inc i ⊗ₘ F.inc j) ≫ g) : f = g := by
  apply F.map_ext (tensorRight A)
  intro i
  apply F.map_ext (tensorLeft (V i))
  intro j
  simpa only [tensorHom_def', Category.assoc] using! h i j

theorem triple_ext {Y : C} {f g : (A ⊗ A) ⊗ A ⟶ Y}
    (h : ∀ i j k, ((F.inc i ⊗ₘ F.inc j) ⊗ₘ F.inc k) ≫ f =
      ((F.inc i ⊗ₘ F.inc j) ⊗ₘ F.inc k) ≫ g) : f = g := by
  apply F.map_ext ((tensorRight A) ⋙ (tensorRight A))
  intro i
  apply F.map_ext ((tensorLeft (V i)) ⋙ (tensorRight A))
  intro j
  apply F.map_ext (tensorLeft (V i ⊗ V j))
  intro k
  simpa only [tensorHom_def', comp_whiskerRight, Category.assoc] using! h i j k

/-- Assemble the blocks of a multiplication on the chosen direct sum. -/
def assemble (x : Table V) : A ⊗ A ⟶ A :=
  ∑ i, ∑ j, (F.proj i ⊗ₘ F.proj j) ≫ ∑ k, x i j k ≫ F.inc k

/-- Restrict the product to two summands and project onto the third. -/
def table (m : A ⊗ A ⟶ A) : Table V := fun i j k =>
  (F.inc i ⊗ₘ F.inc j) ≫ m ≫ F.proj k

theorem inc_assemble (x : Table V) (i j : ι) :
    (F.inc i ⊗ₘ F.inc j) ≫ F.assemble x = ∑ k, x i j k ≫ F.inc k := by
  rw [assemble, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Preadditive.comp_sum, Finset.sum_eq_single j]
    · rw [tensorHom_comp_tensorHom_assoc, F.same, F.same, id_tensorHom_id, Category.id_comp]
    · intro k _ ne
      rw [tensorHom_comp_tensorHom_assoc, F.diff ne.symm]
      simp [MonoidalCategory.tensorHom_def]
    · simp
  · intro k _ ne
    rw [Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [tensorHom_comp_tensorHom_assoc, F.diff ne.symm]
    simp [MonoidalCategory.tensorHom_def]
  · simp

@[simp] theorem table_assemble (x : Table V) : F.table (F.assemble x) = x := by
  funext i j k
  rw [table, ← Category.assoc, F.inc_assemble, Preadditive.sum_comp, Finset.sum_eq_single k]
  · rw [Category.assoc, F.same, Category.comp_id]
  · intro l _ ne
    rw [Category.assoc, F.diff ne, comp_zero]
  · simp

omit [MonoidalPreadditive C] in
theorem expansion (m : A ⊗ A ⟶ A) (i j : ι) :
    (F.inc i ⊗ₘ F.inc j) ≫ m = ∑ k, F.table m i j k ≫ F.inc k := by
  simp only [table, Category.assoc, ← Preadditive.comp_sum, F.total, Category.comp_id]

@[simp] theorem assemble_table (m : A ⊗ A ⟶ A) : F.assemble (F.table m) = m := by
  apply F.tensor_ext
  intro i j
  rw [F.inc_assemble, ← F.expansion]

/-- Multiplications with the same blocks are identified by the comparison
between the two direct sum presentations. -/
theorem respects (m : A ⊗ A ⟶ A) (n : B ⊗ B ⟶ B)
    (same : F.table m = G.table n) :
    m ≫ (F.change G).hom = ((F.change G).hom ⊗ₘ (F.change G).hom) ≫ n := by
  apply F.tensor_ext
  intro i j
  rw [← Category.assoc, F.expansion, tensorHom_comp_tensorHom_assoc,
    F.inc_change, F.inc_change, G.expansion, same]
  simp only [Preadditive.sum_comp, Category.assoc, inc_change]

/-- A single intermediate-channel sum is precisely a block of associativity. -/
theorem block (m : A ⊗ A ⟶ A) (i j k l) : Equation (F.table m) i j k l ↔
      ((F.inc i ⊗ₘ F.inc j) ⊗ₘ F.inc k) ≫ (m ▷ A ≫ m) ≫ F.proj l =
      ((F.inc i ⊗ₘ F.inc j) ⊗ₘ F.inc k) ≫ ((α_ A A A).hom ≫ A ◁ m ≫ m) ≫ F.proj l := by
    rw [Category.assoc (m ▷ A), Category.assoc (α_ A A A).hom, Category.assoc (A ◁ m),
      tensorHom_comp_whiskerRight_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, F.expansion m i j, F.expansion m j k,
      sum_tensor, tensor_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Equation, ← whiskerRight_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc (F.inc i), table]

/-- Restricting the associator to each input triple and output proves
the usual intermediate-channel sum criterion. -/
theorem associative_iff (m : A ⊗ A ⟶ A) :
    m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m ↔ ∀ i j k l, Equation (F.table m) i j k l := by
  constructor
  · intro h i j k l
    rw [F.block, h]
  · intro h
    apply F.triple_ext
    intro i j k
    apply F.ext_to
    intro l
    simpa only [Category.assoc] using (F.block m i j k l).mp (h i j k l)

/-- It suffices to check triples with no unit input. -/
theorem associative_of_interior (m : A ⊗ A ⟶ A) (u : 𝟙_ C ⟶ A)
    {a : ι} (e : V a ≅ 𝟙_ C) (unit : F.inc a = e.hom ≫ u)
    (left : u ▷ A ≫ m = (λ_ A).hom) (right : A ◁ u ≫ m = (ρ_ A).hom)
    (eq : ∀ i j k l, i ≠ a → j ≠ a → k ≠ a → Equation (F.table m) i j k l) :
    m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m := by
  let L := m ▷ A ≫ m
  let R := (α_ A A A).hom ≫ A ◁ m ≫ m
  have l : (u ▷ A) ▷ A ≫ L = (u ▷ A) ▷ A ≫ R := by
    dsimp only [L, R]
    rw [← comp_whiskerRight_assoc, left, leftUnitor_whiskerRight_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, left, leftUnitor_naturality]
  have c : (A ◁ u) ▷ A ≫ L = (A ◁ u) ▷ A ≫ R := by
    dsimp only [L, R]
    rw [← comp_whiskerRight_assoc, right, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, left, triangle_assoc]
  have r : (A ⊗ A) ◁ u ≫ L = (A ⊗ A) ◁ u ≫ R := by
    dsimp only [L, R]
    rw [whisker_exchange_assoc, right, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, right, ← rightUnitor_tensor_hom_assoc, rightUnitor_naturality]
  change L = R
  apply F.triple_ext
  intro i j k
  by_cases hi : i = a
  · subst i
    simp only [unit, tensorHom_def', comp_whiskerRight, Category.assoc, l]
  by_cases hj : j = a
  · subst j
    rw [unit, MonoidalCategory.tensorHom_def (F.inc i), whiskerLeft_comp]
    simp only [tensorHom_def', comp_whiskerRight, Category.assoc, c]
  by_cases hk : k = a
  · subst k
    simp only [unit, MonoidalCategory.tensorHom_def _ (e.hom ≫ u), whiskerLeft_comp,
      Category.assoc, r]
  apply F.ext_to
  intro w
  simpa only [L, R, Category.assoc] using (F.block m i j k w).mp (eq i j k w hi hj hk)

/-- Assemble a unital associative algebra from its channel data.
The two unit conditions use only individual product blocks. -/
@[instance_reducible] def algebra {a : ι} (e : V a ≅ 𝟙_ C) (x : Table V)
    (lu : ∀ i k, x a i k = e.hom ▷ V i ≫ (λ_ (V i)).hom ≫ F.inc i ≫ F.proj k)
    (ru : ∀ i k, x i a k = V i ◁ e.hom ≫ (ρ_ (V i)).hom ≫ F.inc i ≫ F.proj k)
    (eq : ∀ i j k l, i ≠ a → j ≠ a → k ≠ a → Equation x i j k l) : MonObj A := by
  let m := F.assemble x
  let u := e.inv ≫ F.inc a
  have left : u ▷ A ≫ m = (λ_ A).hom := by
    apply F.map_ext (tensorLeft (𝟙_ C))
    intro i
    apply F.ext_to
    intro k
    change ((𝟙_ C) ◁ F.inc i ≫ u ▷ A ≫ m) ≫ F.proj k =
      ((𝟙_ C) ◁ F.inc i ≫ (λ_ A).hom) ≫ F.proj k
    rw [← tensorHom_def'_assoc, leftUnitor_naturality]
    dsimp only [u]
    rw [← whiskerRight_comp_tensorHom_assoc, Category.assoc, Category.assoc (F.inc a ⊗ₘ _),
      show (F.inc a ⊗ₘ F.inc i) ≫ m ≫ F.proj k = x a i k from
        congrFun (congrFun (congrFun (F.table_assemble x) a) i) k,
      lu, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
      Category.assoc]
  have right : A ◁ u ≫ m = (ρ_ A).hom := by
    apply F.map_ext (tensorRight (𝟙_ C))
    intro i
    apply F.ext_to
    intro k
    change (F.inc i ▷ (𝟙_ C) ≫ A ◁ u ≫ m) ≫ F.proj k =
      (F.inc i ▷ (𝟙_ C) ≫ (ρ_ A).hom) ≫ F.proj k
    rw [← MonoidalCategory.tensorHom_def_assoc, rightUnitor_naturality]
    dsimp only [u]
    rw [← whiskerLeft_comp_tensorHom_assoc, Category.assoc, Category.assoc (F.inc i ⊗ₘ _),
      show (F.inc i ⊗ₘ F.inc a) ≫ m ≫ F.proj k = x i a k from
        congrFun (congrFun (congrFun (F.table_assemble x) i) a) k,
      ru, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
      Category.assoc]
  exact {
    one := u, mul := m, one_mul := left, mul_one := right
    mul_assoc := F.associative_of_interior m u e (by simp [u]) left right
      (by rw [show F.table m = x from F.table_assemble x]; exact eq) }

end Frame

end CatLib.AlgebraBlocks

namespace CatLib.AlgebraBlocks.Frame
open CategoryTheory MonoidalCategory MonoidalPreadditive Limits MonObj
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {ι : Type*} [Fintype ι] {V : ι → C} [∀ i, Simple (V i)]
    {A : C} [MonObj A] (F : Frame V A) {a : ι}

/-- For a multiplicity-free sum of simples with a diagonal pairing into
the unit, nonvanishing of the caps forces simplicity of the regular
module. A nonzero right ideal has a nonzero projection onto some summand.
Pairing with the matching summand makes its unit projection nonzero. -/
theorem simple_regular (e : V a ≅ 𝟙_ C) (unit : F.inc a = e.hom ≫ η[A])
    (other : ∀ i, i ≠ a → ∀ g : V a ⟶ V i, g = 0)
    (caps : ∀ i, i ≠ a → F.table μ[A] i i a ≠ 0)
    (cross : ∀ i j, i ≠ j → F.table μ[A] i j a = 0) :
    Simple (RightModules.regular A) := by
  have nonzero : 𝟙 A ≠ 0 := by
    intro z
    exact id_nonzero (V a) (by rw [← F.same, ← Category.id_comp (F.proj a),
      z, zero_comp, comp_zero])
  apply Frobenius.SimpleQuotient.regular_simple k A nonzero
  intro Y j _ nj ideal
  obtain ⟨b, hb⟩ := ideal
  have su : j ≫ F.proj a ≠ 0 := by
    intro van
    apply nj
    apply F.ext_to
    intro i
    rw [zero_comp]
    by_cases hi : i = a
    · exact hi.symm ▸ van
    by_contra np
    let : Epi (j ≫ F.proj i) := epi_of_nonzero_to_simple np
    let : Projective (V i) := FusionCategory.projective k _
    let f := Projective.factorThru (𝟙 (V i)) (j ≫ F.proj i)
    have hf : (f ≫ j) ≫ F.proj i = 𝟙 _ := by
      rw [Category.assoc]
      exact Projective.factorThru_comp _ _
    have z : ((f ≫ j) ⊗ₘ F.inc i) ≫ μ[A] ≫ F.proj a = 0 := by
      rw [tensorHom_def', comp_whiskerRight, Category.assoc, Category.assoc,
        ← Category.assoc (j ▷ A), ← hb, Category.assoc, van, comp_zero, comp_zero, comp_zero]
    have expand : f ≫ j = ∑ l, ((f ≫ j) ≫ F.proj l) ≫ F.inc l := by
      simp only [Category.assoc, ← Preadditive.comp_sum, F.total, Category.comp_id]
    rw [expand, sum_tensor, Preadditive.sum_comp, Finset.sum_eq_single i] at z
    · rw [hf, Category.id_comp] at z
      exact caps i hi z
    · intro l _ ne
      rw [← whiskerRight_comp_tensorHom_assoc]
      change _ ≫ F.table μ[A] l i a = 0
      rw [cross l i ne, comp_zero]
    · simp
  let : Epi (j ≫ F.proj a) := epi_of_nonzero_to_simple su
  let : Projective (V a) := FusionCategory.projective k _
  let g := Projective.factorThru (𝟙 (V a)) (j ≫ F.proj a)
  have hg : g ≫ j = F.inc a := by
    apply F.ext_to
    intro i
    by_cases h : i = a
    · subst i
      rw [Category.assoc, F.same]
      exact Projective.factorThru_comp _ _
    rw [other i h ((g ≫ j) ≫ F.proj i), F.diff (Ne.symm h)]
  have hη : (e.inv ≫ g) ≫ j = η[A] := by rw [Category.assoc, hg, unit, Iso.inv_hom_id_assoc]
  apply epi_of_epi_fac (g := j) (f := (e.inv ≫ g) ▷ A ≫ b) (h := (λ_ A).hom)
  rw [Category.assoc, hb, ← comp_whiskerRight_assoc, hη, MonObj.one_mul]

/-- Conversely, in a simple regular algebra with a diagonal pairing every
unit channel is nonzero. -/
theorem cap_ne_zero [Simple (RightModules.regular A)]
    (cross : ∀ i j, i ≠ j → F.table μ[A] i j a = 0) (i : ι) :
    F.table μ[A] i i a ≠ 0 := by
  intro z
  have van : F.inc i ▷ A ≫ μ[A] ≫ F.proj a = 0 := by
    apply F.map_ext (tensorLeft (V i))
    intro j
    change V i ◁ F.inc j ≫ F.inc i ▷ A ≫ μ[A] ≫ F.proj a = _ ≫ 0
    rw [← tensorHom_def'_assoc, comp_zero]
    by_cases h : i = j
    · exact h ▸ z
    · exact cross i j h
  let D := rightModuleMonad A
  let R := RightModules.regular A
  let b : D.free.obj (V i) ⟶ R := D.free.map (F.inc i) ≫ ⟨R.a, R.assoc.symm⟩
  have nz : b ≠ 0 := by
    intro zero
    have he := congrArg Monad.Algebra.Hom.f zero
    change F.inc i ▷ A ≫ μ[A] = 0 at he
    have eq := MonObj.mul_one_hom (F.inc i)
    rw [tensorHom_def'_assoc, he, comp_zero] at eq
    have zi : F.inc i = 0 := (cancel_epi (ρ_ (V i)).hom).mp (by simpa using eq.symm)
    exact id_nonzero (V i) (by rw [← F.same, zi, zero_comp])
  let : Epi b := epi_of_nonzero_to_simple nz
  let : Epi b.f := D.forget.map_epi b
  have zero : F.proj a = 0 := (cancel_epi b.f).mp (by
    rw [comp_zero]
    change (F.inc i ▷ A ≫ μ[A]) ≫ F.proj a = 0
    rw [Category.assoc, van])
  exact id_nonzero (V a) (by rw [← F.same, zero, comp_zero])

end CatLib.AlgebraBlocks.Frame
