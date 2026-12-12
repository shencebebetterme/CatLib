module

public import CatLib.TQFT.Blocks

/-!
# Functoriality of marked surface blocks

The tensor of a list of labelled flags uses each morphism once, in the
specified order. The flags can distinguish repeated occurrences of the
same object. All maps preserve the bracketing in `surfaceBlock`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.ModularFunctor
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {ι : Type*}
    {U V W : ι → C} {H K J : C}

/-- Tensor the component maps `f i` in flag order, ending in `𝟙 (𝟙_ C)`. -/
def wordMap (f : ∀ i, U i ⟶ V i) :
    (A : List ι) → (word (A.map U) ⟶ word (A.map V))
  | [] => 𝟙 (𝟙_ C)
  | i :: A => f i ⊗ₘ wordMap f A

@[simp] theorem wordMap_id (A : List ι) :
    wordMap (fun i => 𝟙 (U i)) A = 𝟙 _ := by
  induction A with
  | nil => rfl
  | cons i A ih => rw [wordMap, ih]; exact id_tensorHom_id _ _

theorem wordMap_comp (f : ∀ i, U i ⟶ V i) (q : ∀ i, V i ⟶ W i) (A : List ι) :
    wordMap (fun i => f i ≫ q i) A = wordMap f A ≫ wordMap q A := by
  induction A with
  | nil => exact (Category.id_comp _).symm
  | cons i A ih => rw [wordMap, wordMap, wordMap, ih, tensorHom_comp_tensorHom]

/-- Tensor `h` on each handle and `f i` on the labelled circles. -/
def surfaceTensorMap (h : H ⟶ K) (f : ∀ i, U i ⟶ V i) (A : List ι) :
    (g : ℕ) → (word (List.replicate g H ++ A.map U) ⟶ word (List.replicate g K ++ A.map V))
  | 0 => wordMap f A
  | g+1 => h ⊗ₘ surfaceTensorMap h f A g

@[simp] theorem surfaceTensorMap_id (A : List ι) (g : ℕ) :
    surfaceTensorMap (𝟙 H) (fun i => 𝟙 (U i)) A g = 𝟙 _ := by
  induction g with
  | zero => exact wordMap_id A
  | succ g ih => rw [surfaceTensorMap, ih]; exact id_tensorHom_id _ _

theorem surfaceTensorMap_comp (h : H ⟶ K) (l : K ⟶ J) (f : ∀ i, U i ⟶ V i)
    (q : ∀ i, V i ⟶ W i) (A : List ι) (g : ℕ) :
    surfaceTensorMap (h ≫ l) (fun i => f i ≫ q i) A g =
      surfaceTensorMap h f A g ≫ surfaceTensorMap l q A g := by
  induction g with
  | zero => exact wordMap_comp f q A
  | succ g ih =>
    rw [surfaceTensorMap, surfaceTensorMap, surfaceTensorMap, ih, tensorHom_comp_tensorHom]

variable (k : Type*) [Field k] [Preadditive C] [Linear k C]

/-- The map `V(g,U) → V(g,V)` acts on a state by postcomposition. -/
def blockMap (h : H ⟶ K) (f : ∀ i, U i ⟶ V i) (g : ℕ) (A : List ι) :
    surfaceBlock H g (A.map U) →ₗ[k] surfaceBlock K g (A.map V) :=
  Linear.rightComp k (𝟙_ C) (surfaceTensorMap h f A g)

@[simp] theorem blockMap_id (g : ℕ) (A : List ι) :
    blockMap k (𝟙 H) (fun i => 𝟙 (U i)) g A = LinearMap.id := by
  ext x
  change x ≫ surfaceTensorMap _ _ _ _ = x
  rw [surfaceTensorMap_id, Category.comp_id]

theorem blockMap_comp (h : H ⟶ K) (l : K ⟶ J) (f : ∀ i, U i ⟶ V i)
    (q : ∀ i, V i ⟶ W i) (g : ℕ) (A : List ι) :
    blockMap k (h ≫ l) (fun i => f i ≫ q i) g A =
      (blockMap k l q g A).comp (blockMap k h f g A) := by
  ext x
  change x ≫ surfaceTensorMap (h ≫ l) (fun i => f i ≫ q i) A g = (x ≫ _) ≫ _
  rw [surfaceTensorMap_comp, Category.assoc]

/-- An isomorphism on the handle and each label induces a linear
equivalence of state spaces, with inverse given componentwise. -/
def blockCongr (h : H ≅ K) (f : ∀ i, U i ≅ V i) (g : ℕ) (A : List ι) :
    surfaceBlock H g (A.map U) ≃ₗ[k] surfaceBlock K g (A.map V) :=
  LinearEquiv.ofLinearMap (blockMap k h.hom (fun i => (f i).hom) g A)
    (blockMap k h.inv (fun i => (f i).inv) g A)
    (by rw [← blockMap_comp]; simp)
    (by rw [← blockMap_comp]; simp)

end CatLib.ModularFunctor
