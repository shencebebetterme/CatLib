/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.Simplices
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

@[expose] public section
/-! # Maps out of boundaries of simplices and maps into nerves of preorders -/

universe u

open CategoryTheory Simplicial Opposite Limits SSet

namespace SSet

namespace boundary

variable {n : ℕ}

variable {X : SSet.{u}}

end boundary

end SSet

namespace InfinityCat

variable {X : SSet.{u}}

/-- The `i`-th face of the simplex of a map `τ : Δ[n + 1] ⟶ X` is the simplex of the
restriction of `τ` along the `i`-th coface map. -/
lemma yonedaEquiv_δ_comp {n : ℕ} (i : Fin (n + 2)) (τ : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ i ≫ τ) = X.δ i (SSet.yonedaEquiv τ) :=
  (yonedaEquiv_naturality (SimplexCategory.δ i) τ).symm

/-- A map `τ : Δ[n + 1] ⟶ X` extends `σ : ∂Δ[n + 1] ⟶ X` exactly when every face of the
simplex of `τ` is the corresponding face of `σ`. -/
lemma boundary_ι_comp_eq_iff {n : ℕ} (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (τ : Δ[n + 1] ⟶ X) :
    ∂Δ[n + 1].ι ≫ τ = σ ↔
      ∀ i, X.δ i (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (boundary.ι i ≫ σ) := by
  constructor
  · rintro rfl i
    rw [← yonedaEquiv_δ_comp, boundary.ι_ι_assoc]
  · intro h
    refine boundary.hom_ext fun i ↦ SSet.yonedaEquiv.injective ?_
    rw [boundary.ι_ι_assoc, yonedaEquiv_δ_comp, h]

/-- The `i`-th face inclusion `Δ[n] ⟶ ∂Δ[n + 1]` sends the vertex `j` to the vertex
`i.succAbove j`. -/
lemma boundary_ι_app_vertex (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (boundary.ι.{u} i).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) =
      boundaryVertex n (i.succAbove j) := by
  apply Subtype.ext
  change (boundary.ι.{u} i ≫ ∂Δ[n + 1].ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = _
  rw [boundary.ι_ι]
  rfl

/-- The source of the edge of a map `g : Δ[1] ⟶ X` is the image of the vertex `0`. -/
lemma δ_one_yonedaEquiv (g : (Δ[1] : SSet.{u}) ⟶ X) :
    X.δ 1 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← yonedaEquiv_δ_comp, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The target of the edge of a map `g : Δ[1] ⟶ X` is the image of the vertex `1`. -/
lemma δ_zero_yonedaEquiv (g : (Δ[1] : SSet.{u}) ⟶ X) :
    X.δ 0 (SSet.yonedaEquiv g) = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  rw [← yonedaEquiv_δ_comp, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The vertex of a map `g : Δ[0] ⟶ X` is the image of the unique vertex of `Δ[0]`. -/
lemma yonedaEquiv_zero (g : (Δ[0] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv g = g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← Category.id_comp g, yonedaEquiv_comp]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The edge of `X` from the image of the vertex `0` to the image of the vertex `1` under a
map `Δ[1] ⟶ X`. -/
def edgeOfHom (g : (Δ[1] : SSet.{u}) ⟶ X) :
    Edge (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) :=
  Edge.mk (SSet.yonedaEquiv g) (δ_one_yonedaEquiv g) (δ_zero_yonedaEquiv g)

/-! ### The boundary of `Δ[1]` -/

/-- A map `∂Δ[1] ⟶ X` extends to `Δ[1]` exactly when there is an edge from the image of the
vertex `0` to the image of the vertex `1`. -/
lemma boundary_one_extension_iff (σ : (∂Δ[1] : SSet.{u}) ⟶ X) :
    (∃ τ : Δ[1] ⟶ X, ∂Δ[1].ι ≫ τ = σ) ↔
      Nonempty (Edge (σ.app _ (boundaryVertex 0 0)) (σ.app _ (boundaryVertex 0 1))) := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨edgeOfHom τ⟩
  · rintro ⟨e⟩
    refine ⟨SSet.yonedaEquiv.symm e.edge, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex]
    fin_cases i
    · exact e.tgt_eq
    · exact e.src_eq

/-! ### The boundary of `Δ[2]` -/

/-- The source of the `i`-th edge of a map `∂Δ[2] ⟶ X`. -/
lemma boundary_two_src (σ : (∂Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    X.δ 1 (SSet.yonedaEquiv (boundary.ι i ≫ σ)) =
      σ.app _ (boundaryVertex 1 (i.succAbove 0)) := by
  rw [δ_one_yonedaEquiv, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]

/-- The target of the `i`-th edge of a map `∂Δ[2] ⟶ X`. -/
lemma boundary_two_tgt (σ : (∂Δ[2] : SSet.{u}) ⟶ X) (i : Fin 3) :
    X.δ 0 (SSet.yonedaEquiv (boundary.ι i ≫ σ)) =
      σ.app _ (boundaryVertex 1 (i.succAbove 1)) := by
  rw [δ_zero_yonedaEquiv, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]

/-- The edge from the vertex `0` to the vertex `1` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₀₁ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 0)) (σ.app _ (boundaryVertex 1 1)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 2 ≫ σ)) (boundary_two_src σ 2) (boundary_two_tgt σ 2)

/-- The edge from the vertex `1` to the vertex `2` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₁₂ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 1)) (σ.app _ (boundaryVertex 1 2)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 0 ≫ σ)) (boundary_two_src σ 0) (boundary_two_tgt σ 0)

/-- The edge from the vertex `0` to the vertex `2` in the image of a map `∂Δ[2] ⟶ X`. -/
def boundaryTwoEdge₀₂ (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    Edge (σ.app _ (boundaryVertex 1 0)) (σ.app _ (boundaryVertex 1 2)) :=
  Edge.mk (SSet.yonedaEquiv (boundary.ι 1 ≫ σ)) (boundary_two_src σ 1) (boundary_two_tgt σ 1)

/-- A map `∂Δ[2] ⟶ X` extends to `Δ[2]` exactly when its three edges bound a `2`-simplex. -/
lemma boundary_two_extension_iff (σ : (∂Δ[2] : SSet.{u}) ⟶ X) :
    (∃ τ : Δ[2] ⟶ X, ∂Δ[2].ι ≫ τ = σ) ↔
      Nonempty (Edge.CompStruct (boundaryTwoEdge₀₁ σ) (boundaryTwoEdge₁₂ σ)
        (boundaryTwoEdge₀₂ σ)) := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h := (boundary_ι_comp_eq_iff σ τ).1 hτ
    exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) (h 2) (h 0) (h 1)⟩
  · rintro ⟨c⟩
    refine ⟨SSet.yonedaEquiv.symm c.simplex, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_⟩
    rw [Equiv.apply_symm_apply]
    fin_cases i
    · exact c.d₀
    · exact c.d₁
    · exact c.d₂

/-! ### Coskeletal targets -/

/-- A map into a `2`-coskeletal simplicial set extends uniquely along any map that is
bijective on simplices of dimension at most `2`. -/
theorem existsUnique_extension_of_isCoskeletal {A B : SSet.{u}}
    [SimplicialObject.IsCoskeletal X 2] (i : A ⟶ B)
    (hi : ∀ k : ℕ, k ≤ 2 → Function.Bijective (i.app (op ⦋k⦌))) (σ : A ⟶ X) :
    ∃! τ : B ⟶ X, i ≫ τ = σ := by
  let L := (SimplexCategory.Truncated.inclusion 2).op
  let e : ∀ K : SSet.{u}, (K ⟶ X) ≃ (L ⋙ K ⟶ L ⋙ X) := fun K ↦
    Functor.homEquivOfIsRightKanExtension X (𝟙 (L ⋙ X)) K
  have he : ∀ (K : SSet.{u}) (φ : K ⟶ X), e K φ = Functor.whiskerLeft L φ := fun K φ ↦ by
    simp [e, Functor.homEquivOfIsRightKanExtension]
  have : IsIso (Functor.whiskerLeft L i) := by
    have : ∀ d, IsIso ((Functor.whiskerLeft L i).app d) := by
      rintro ⟨⟨d, hd⟩⟩
      induction d using SimplexCategory.rec with | _ k =>
      rw [isIso_iff_bijective]
      exact hi k hd
    exact NatIso.isIso_of_isIso_app _
  refine ⟨(e B).symm (inv (Functor.whiskerLeft L i) ≫ e A σ), ?_, ?_⟩
  · apply (e A).injective
    rw [he, Functor.whiskerLeft_comp, ← he B, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]
  · intro τ hτ
    rw [Equiv.eq_symm_apply, ← hτ, he, he, Functor.whiskerLeft_comp, IsIso.inv_hom_id_assoc]

/-- The inclusion of the boundary of `Δ[m]` is bijective on simplices of dimension less than
`m`. -/
lemma boundary_ι_app_bijective {m k : ℕ} (h : k < m) :
    Function.Bijective ((∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι.app (op ⦋k⦌)) := by
  refine ⟨fun a b hab ↦ Subtype.ext hab, fun y ↦ ⟨⟨y, ?_⟩, rfl⟩⟩
  rw [boundary_obj_eq_univ k m h]
  exact Set.mem_univ y

/-- Every map from the boundary of `Δ[m]`, `m ≥ 3`, to a `2`-coskeletal simplicial set
extends uniquely to `Δ[m]`. -/
theorem existsUnique_boundary_extension_of_isCoskeletal [SimplicialObject.IsCoskeletal X 2]
    {m : ℕ} (hm : 3 ≤ m) (σ : (∂Δ[m] : SSet.{u}) ⟶ X) :
    ∃! τ : Δ[m] ⟶ X, ∂Δ[m].ι ≫ τ = σ :=
  existsUnique_extension_of_isCoskeletal _ (fun _ hk ↦ boundary_ι_app_bijective (by omega)) σ

end InfinityCat

/-! ### Boundaries of simplices in the nerve of a category -/

namespace InfinityCat

section Nerve

universe v

variable {C : Type u} [Category.{v} C]

/-- In the nerve of a category, a triangle of edges bounds a `2`-simplex exactly when the
corresponding triangle of morphisms commutes. -/
lemma nerve_nonempty_compStruct_iff {x₀ x₁ x₂ : ComposableArrows C 0}
    (e₀₁ : (nerve C).Edge x₀ x₁) (e₁₂ : (nerve C).Edge x₁ x₂) (e₀₂ : (nerve C).Edge x₀ x₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      nerve.homEquiv e₀₁ ≫ nerve.homEquiv e₁₂ = nerve.homEquiv e₀₂ := by
  obtain ⟨x₀, rfl⟩ := nerveEquiv.symm.surjective x₀
  obtain ⟨x₁, rfl⟩ := nerveEquiv.symm.surjective x₁
  obtain ⟨x₂, rfl⟩ := nerveEquiv.symm.surjective x₂
  obtain ⟨f₀₁, rfl⟩ := nerve.edgeMk_surjective e₀₁
  obtain ⟨f₁₂, rfl⟩ := nerve.edgeMk_surjective e₁₂
  obtain ⟨f₀₂, rfl⟩ := nerve.edgeMk_surjective e₀₂
  simp only [nerve.homEquiv_edgeMk]
  exact nerve.nonempty_compStruct_iff _ _ _

end Nerve

end InfinityCat

/-! ### Maps into the nerve of a preorder -/

namespace InfinityCat

section Preorder

open MonoidalCategory CartesianMonoidalCategory

variable {P : Type u} [Preorder P] {X Y : SSet.{u}}

/-- The vertex `i` of a simplex of a simplicial set. -/
def vertexOf {n : SimplexCategoryᵒᵖ} (x : X.obj n) (i : Fin (n.unop.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x

/-! ### Maps out of `X ⊗ Δ[1]` -/

/-- A constant map sends every vertex to the chosen vertex. -/
lemma const_app_zero (y : Y _⦋0⦌) (x : X _⦋0⦌) : (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id]
  exact congrFun (congrArg (fun g : Y _⦋0⦌ ⟶ Y _⦋0⦌ ↦ (g : Y _⦋0⦌ → Y _⦋0⦌)) (Y.map_id _)) y

/-- Two maps out of a simplicial set without vertices are equal. -/
lemma hom_ext_of_isEmpty_vertex [IsEmpty (X _⦋0⦌)] (f g : X ⟶ Y) : f = g := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  exact isEmptyElim (vertexOf x 0)

/-- The vertex of `X ⊗ Δ[1]` over the vertex `0` of `Δ[1]` is the image under `ι₀`. -/
lemma ι₀_app_zero (x : X _⦋0⦌) :
    (ι₀ : X ⟶ X ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 0) :=
  Prod.ext rfl (const_app_zero (X := X) (Y := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) x)

/-- The vertex of `X ⊗ Δ[1]` over the vertex `1` of `Δ[1]` is the image under `ι₁`. -/
lemma ι₁_app_zero (x : X _⦋0⦌) :
    (ι₁ : X ⟶ X ⊗ Δ[1]).app _ x = (x, stdSimplex.obj₀Equiv.symm 1) :=
  Prod.ext rfl (const_app_zero (X := X) (Y := Δ[1]) (stdSimplex.obj₀Equiv.symm 1) x)

end Preorder

/-! ### Horns -/

section Horn

open MonoidalCategory CartesianMonoidalCategory

variable {P : Type u} [Preorder P] {X Y : SSet.{u}}

/-- The horn `Λ[1, 1]` consists of the vertex `1` of `Δ[1]` and its degeneracies. -/
lemma horn_one_one_ι :
    (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = const (stdSimplex.obj₀Equiv.symm 1) := by
  apply NatTrans.ext
  funext n
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  obtain ⟨x, hx⟩ := x
  refine stdSimplex.ext _ _ fun j ↦ ?_
  change x j = 1
  have h2 : ∀ y : Fin (1 + 1), y = 0 ∨ y = 1 := by decide
  obtain h0 | h1 := h2 (x j)
  · refine absurd ?_ hx
    rw [Set.eq_univ_iff_forall]
    intro k
    obtain rfl | rfl := h2 k
    · exact Or.inl ⟨j, h0⟩
    · exact Or.inr rfl
  · exact h1

/-- The vertex `1` of `Δ[1]`, as a vertex of the horn `Λ[1, 1]`. -/
def hornOneVertex : (Λ[1, 1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm 1, by
    rw [mem_horn_iff]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2))) ∪ {1} := h ▸ Set.mem_univ _
    obtain ⟨j, hj⟩ | h0 := h0
    · exact absurd (show (1 : Fin 2) = 0 from hj) (by decide)
    · exact absurd h0 (by decide)⟩

end Horn

/-! ### Simplicial sets with exactly one simplex in every dimension -/

section Unique

open MonoidalCategory CartesianMonoidalCategory

variable {A B X Y : SSet.{u}}

/-- A simplicial homotopy from `f` to `g`, given by a map `h : X ⊗ Δ[1] ⟶ Y` restricting to `f`
and `g` over the two vertices of `Δ[1]`. -/
def homotopyMk {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (Set.notMem_empty _ x.1.2).elim

/-- A simplicial set without vertices has no simplices. -/
lemma isEmpty_obj_of_isEmpty [IsEmpty (X _⦋0⦌)] (n : SimplexCategoryᵒᵖ) : IsEmpty (X.obj n) :=
  ⟨fun x ↦ isEmptyElim (vertexOf x 0)⟩

/-- A simplicial set without vertices has a map to every simplicial set. -/
lemma nonempty_hom_of_isEmpty (Y : SSet.{u}) [IsEmpty (X _⦋0⦌)] : Nonempty (X ⟶ Y) :=
  ⟨{ app := fun n ↦ ↾fun x ↦ ((isEmpty_obj_of_isEmpty n).false x).elim
     naturality := fun n m φ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact ((isEmpty_obj_of_isEmpty n).false x).elim }⟩

/-- Whiskering with the constant map at the vertex `1` of `Δ[1]` is the first projection
followed by `ι₁`. -/
lemma whiskerLeft_const_one (S A : SSet.{u}) :
    S ◁ (const (stdSimplex.obj₀Equiv.symm 1) : A ⟶ Δ[1]) = fst S A ≫ ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc, ι₁_snd]
    rfl

end Unique

end InfinityCat
