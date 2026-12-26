/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HomotopyFiberProduct
public import CatLib.HigherCategory.PathSpace.Laws

@[expose] public section
/-! # The homotopy fibre product of simplicial sets: maps into it and functoriality -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {K L W X Y Z X' Y' Z' X'' Y'' Z'' : SSet.{u}}

variable {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The path of a point of the homotopy fibre product starts at the image of its
`X`-component. -/
@[reassoc]
theorem hoPullback.condition₀ (f : X ⟶ Z) (g : Y ⟶ Z) :
    hoPullback.fst f g ≫ f = hoPullback.path f g ≫ pathSpace.ev Z 0 := by
  have := congrArg (· ≫ CartesianMonoidalCategory.fst Z Z)
    (pullback.condition (f := CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst X Y ≫ f) (CartesianMonoidalCategory.snd X Y ≫ g))
      (g := CartesianMonoidalCategory.lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)))
  simp only [Category.assoc, lift_fst] at this
  exact (Category.assoc _ _ _).trans this

/-- The path of a point of the homotopy fibre product ends at the image of its
`Y`-component. -/
@[reassoc]
theorem hoPullback.condition₁ (f : X ⟶ Z) (g : Y ⟶ Z) :
    hoPullback.snd f g ≫ g = hoPullback.path f g ≫ pathSpace.ev Z 1 := by
  have := congrArg (· ≫ CartesianMonoidalCategory.snd Z Z)
    (pullback.condition (f := CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst X Y ≫ f) (CartesianMonoidalCategory.snd X Y ≫ g))
      (g := CartesianMonoidalCategory.lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)))
  simp only [Category.assoc, lift_snd] at this
  exact (Category.assoc _ _ _).trans this

/-- The map into the homotopy fibre product of `f` and `g` given by a map `a` to `X`, a map
`b` to `Y` and a family of paths `p` in `Z` from `a ≫ f` to `b ≫ g`. -/
noncomputable def hoPullback.mk (a : K ⟶ X) (b : K ⟶ Y) (p : K ⟶ pathSpace Z)
    (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0) (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1) :
    K ⟶ hoPullback f g :=
  pullback.lift (CartesianMonoidalCategory.lift a b) p (by
    ext : 1
    · simp only [Category.assoc, lift_fst, lift_fst_assoc]; exact h₀
    · simp only [Category.assoc, lift_snd, lift_snd_assoc]; exact h₁)

/-- The `X`-component of `hoPullback.mk a b p _ _` is `a`. -/
@[reassoc (attr := simp)]
theorem hoPullback.mk_fst (a : K ⟶ X) (b : K ⟶ Y) (p : K ⟶ pathSpace Z)
    (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0) (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1) :
    hoPullback.mk a b p h₀ h₁ ≫ hoPullback.fst f g = a :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- The `Y`-component of `hoPullback.mk a b p _ _` is `b`. -/
@[reassoc (attr := simp)]
theorem hoPullback.mk_snd (a : K ⟶ X) (b : K ⟶ Y) (p : K ⟶ pathSpace Z)
    (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0) (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1) :
    hoPullback.mk a b p h₀ h₁ ≫ hoPullback.snd f g = b :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- The path component of `hoPullback.mk a b p _ _` is `p`. -/
@[reassoc (attr := simp)]
theorem hoPullback.mk_path (a : K ⟶ X) (b : K ⟶ Y) (p : K ⟶ pathSpace Z)
    (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0) (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1) :
    hoPullback.mk a b p h₀ h₁ ≫ hoPullback.path f g = p :=
  pullback.lift_snd _ _ _

/-- Two maps into a homotopy fibre product agree when their three components agree. -/
theorem hoPullback.hom_ext {φ ψ : K ⟶ hoPullback f g}
    (h₁ : φ ≫ hoPullback.fst f g = ψ ≫ hoPullback.fst f g)
    (h₂ : φ ≫ hoPullback.snd f g = ψ ≫ hoPullback.snd f g)
    (h₃ : φ ≫ hoPullback.path f g = ψ ≫ hoPullback.path f g) : φ = ψ := by
  refine pullback.hom_ext ?_ h₃
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (h₁.trans (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans (h₂.trans (Category.assoc _ _ _).symm)

section lift

variable {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)

/-- The comparison map of a commuting square, written with `hoPullback.mk`: its path component
is the constant path. -/
theorem hoPullback.lift_eq_mk :
    hoPullback.lift w = hoPullback.mk a b (a ≫ f ≫ pathSpace.const Z)
      (by simp only [Category.assoc, pathSpace.const_ev, Category.comp_id])
      (by simp only [Category.assoc, pathSpace.const_ev, Category.comp_id, w]) :=
  rfl

/-- The `X`-component of the comparison map of a commuting square is its top side. -/
@[reassoc (attr := simp)]
theorem hoPullback.lift_fst : hoPullback.lift w ≫ hoPullback.fst f g = a := by
  rw [hoPullback.lift_eq_mk, hoPullback.mk_fst]

/-- The `Y`-component of the comparison map of a commuting square is its left side. -/
@[reassoc (attr := simp)]
theorem hoPullback.lift_snd : hoPullback.lift w ≫ hoPullback.snd f g = b := by
  rw [hoPullback.lift_eq_mk, hoPullback.mk_snd]

/-- The path component of the comparison map of a commuting square is constant. -/
@[reassoc (attr := simp)]
theorem hoPullback.lift_path :
    hoPullback.lift w ≫ hoPullback.path f g = a ≫ f ≫ pathSpace.const Z := by
  rw [hoPullback.lift_eq_mk, hoPullback.mk_path]

/-- The comparison map of a commuting square is compatible with precomposition. -/
theorem hoPullback.comp_lift (k : K ⟶ W) :
    k ≫ hoPullback.lift w =
      hoPullback.lift (a := k ≫ a) (b := k ≫ b) (by rw [Category.assoc, w, Category.assoc]) :=
  hoPullback.hom_ext (by simp) (by simp) (by simp)

end lift

section map

variable {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''}

/-- Functoriality of the homotopy fibre product: a map of cospans, that is maps `α`, `β`, `γ`
with `f ≫ γ = α ≫ f'` and `g ≫ γ = β ≫ g'`, induces a map of homotopy fibre products, applying
`α` and `β` to the points and `γ` to the path. -/
noncomputable def hoPullback.map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : hoPullback f g ⟶ hoPullback f' g' :=
  hoPullback.mk (hoPullback.fst f g ≫ α) (hoPullback.snd f g ≫ β)
    (hoPullback.path f g ≫ (ihom Δ[1]).map γ)
    (by rw [Category.assoc, ← hf, hoPullback.condition₀_assoc, Category.assoc,
      pathSpace.map_ev])
    (by rw [Category.assoc, ← hg, hoPullback.condition₁_assoc, Category.assoc,
      pathSpace.map_ev])

/-- The `X`-component of the induced map of homotopy fibre products. -/
@[reassoc (attr := simp)]
theorem hoPullback.map_fst (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    hoPullback.map α β γ hf hg ≫ hoPullback.fst f' g' = hoPullback.fst f g ≫ α :=
  hoPullback.mk_fst _ _ _ _ _

/-- The `Y`-component of the induced map of homotopy fibre products. -/
@[reassoc (attr := simp)]
theorem hoPullback.map_snd (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    hoPullback.map α β γ hf hg ≫ hoPullback.snd f' g' = hoPullback.snd f g ≫ β :=
  hoPullback.mk_snd _ _ _ _ _

/-- The path component of the induced map of homotopy fibre products. -/
@[reassoc (attr := simp)]
theorem hoPullback.map_path (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    hoPullback.map α β γ hf hg ≫ hoPullback.path f' g' =
      hoPullback.path f g ≫ (ihom Δ[1]).map γ :=
  hoPullback.mk_path _ _ _ _ _

/-- The comparison maps of commuting squares are natural: a map of commuting squares
intertwines them. -/
theorem hoPullback.lift_map {a : W ⟶ X} {b : W ⟶ Y} (w : a ≫ f = b ≫ g)
    (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    hoPullback.lift w ≫ hoPullback.map α β γ hf hg =
      hoPullback.lift (a := a ≫ α) (b := b ≫ β) (f := f') (g := g')
        (by rw [Category.assoc, ← hf, ← Category.assoc, w, Category.assoc, hg,
          Category.assoc]) :=
  hoPullback.hom_ext (by simp) (by simp)
    (by simp [pathSpace.const_map, reassoc_of% hf])

end map

section hoFiber

end hoFiber

end HigherCat
