/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.HomotopyClass.Laws
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

@[expose] public section
/-! # Anodyne extensions and homotopy classes of maps -/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Limits Opposite SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y W Z K : SSet.{u}}

/-! ### Maps out of the boundary of the standard 1-simplex -/

/-- A simplex of `∂Δ[1]` is a constant map to `Fin 2`: it is not surjective. -/
theorem boundaryOne_asOrderHom_eq {n : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj n)
    (a b : Fin (n.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom s.1 a = SSet.stdSimplex.asOrderHom s.1 b := by
  by_contra hab
  refine s.2 (fun c => ?_)
  have h2 : ∀ x y z : Fin 2, x ≠ y → z = x ∨ z = y := by decide
  rcases h2 _ _ c hab with h | h
  · exact ⟨a, h.symm⟩
  · exact ⟨b, h.symm⟩

/-- The map `∂Δ[1] ⟶ Z` that is constant with value `z₀` on the simplices at the vertex `0` and
constant with value `z₁` on the simplices at the vertex `1`. -/
noncomputable def boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) : (∂Δ[1] : SSet.{u}) ⟶ Z where
  app n := ↾fun s => if SSet.stdSimplex.asOrderHom s.1 0 = 0 then
    (SSet.const z₀ : (∂Δ[1] : SSet.{u}) ⟶ Z).app n s
    else (SSet.const z₁ : (∂Δ[1] : SSet.{u}) ⟶ Z).app n s
  naturality n m θ := by
    ext s
    have hc : SSet.stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ s).1 0 =
        SSet.stdSimplex.asOrderHom s.1 0 :=
      boundaryOne_asOrderHom_eq s _ _
    have h₀ := NatTrans.naturality_apply (SSet.const z₀ : (∂Δ[1] : SSet.{u}) ⟶ Z) θ s
    have h₁ := NatTrans.naturality_apply (SSet.const z₁ : (∂Δ[1] : SSet.{u}) ⟶ Z) θ s
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
    by_cases h : SSet.stdSimplex.asOrderHom s.1 0 = 0
    · rw [if_pos (hc.trans h), if_pos h]
      exact h₀
    · rw [if_neg (fun h' => h (hc.symm.trans h')), if_neg h]
      exact h₁

/-- The map `boundaryOneDesc z₀ z₁` sends the vertex `0` of `∂Δ[1]` to `z₀`. -/
theorem boundary_ι_one_comp_boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) :
    SSet.boundary.ι (1 : Fin 2) ≫ boundaryOneDesc z₀ z₁ = SSet.const z₀ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have hc : SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv (SSet.boundary.ι.{u} (1 : Fin 2))).1 0 = 0 := by decide
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [boundaryOneDesc, hc, h]

/-- The map `boundaryOneDesc z₀ z₁` sends the vertex `1` of `∂Δ[1]` to `z₁`. -/
theorem boundary_ι_zero_comp_boundaryOneDesc (z₀ z₁ : Z _⦋0⦌) :
    SSet.boundary.ι (0 : Fin 2) ≫ boundaryOneDesc z₀ z₁ = SSet.const z₁ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
  have hc : SSet.stdSimplex.asOrderHom
      (SSet.yonedaEquiv (SSet.boundary.ι.{u} (0 : Fin 2))).1 0 ≠ 0 := by decide
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  simp [boundaryOneDesc, hc, h]

/-! ### Anodyne extensions induce bijections on homotopy classes of maps into Kan complexes -/

/-- For an anodyne extension `f : X ⟶ Y` and a Kan complex `W`, the restriction map
`W^Y ⟶ W^X` has the right lifting property with respect to every monomorphism. -/
theorem hasLiftingProperty_pre_app_of_anodyneExtensions {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) (W : SSet.{u}) [SSet.KanComplex W] :
    HasLiftingProperty j ((MonoidalClosed.pre f).app W) := by
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f j
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom f (terminal.from W)
    terminalIsTerminal
  have h : HasLiftingProperty sq₁₂.ι (terminal.from W) :=
    SSet.anodyneExtensions_pushoutObjObjι' sq₁₂ hf _
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  exact (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ sq₁₃).1 h

/-- A map from the source of an anodyne extension into a Kan complex extends along it. -/
theorem exists_extension_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f)
    [SSet.KanComplex W] (k : X ⟶ W) : ∃ g : Y ⟶ W, f ≫ g = k := by
  have h : HasLiftingProperty f (terminal.from W) :=
    hf _ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have sq : CommSq k f (terminal.from W) (terminal.from Y) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Two maps into a Kan complex whose restrictions along an anodyne extension are homotopic
are homotopic. -/
theorem nonempty_homotopy_of_anodyneExtensions {f : X ⟶ Y} (hf : SSet.anodyneExtensions f)
    [SSet.KanComplex W] {g g' : Y ⟶ W} (H : SSet.Homotopy (f ≫ g) (f ≫ g')) :
    Nonempty (SSet.Homotopy g g') := by
  have : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
      ((MonoidalClosed.pre f).app W) :=
    hasLiftingProperty_pre_app_of_anodyneExtensions _ hf W
  -- the two maps as points of the internal hom
  let c : Δ[0] ⟶ (ihom Y).obj W := curry (fst Y Δ[0] ≫ g)
  let c' : Δ[0] ⟶ (ihom Y).obj W := curry (fst Y Δ[0] ≫ g')
  let top : (∂Δ[1] : SSet.{u}) ⟶ (ihom Y).obj W :=
    boundaryOneDesc (SSet.yonedaEquiv c) (SSet.yonedaEquiv c')
  have htop₁ : SSet.boundary.ι (1 : Fin 2) ≫ top = c := by
    rw [boundary_ι_one_comp_boundaryOneDesc, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have htop₀ : SSet.boundary.ι (0 : Fin 2) ≫ top = c' := by
    rw [boundary_ι_zero_comp_boundaryOneDesc, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  -- restriction of the cylinder to its two ends
  have hδ₁ : ∀ (K : SSet.{u}), K ◁ SSet.stdSimplex.δ (1 : Fin 2) = fst K Δ[0] ≫ SSet.ι₀ := by
    intro K
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.stdSimplex.δ_one_eq_const,
      SSet.comp_const, SSet.comp_const]
  have hδ₀ : ∀ (K : SSet.{u}), K ◁ SSet.stdSimplex.δ (0 : Fin 2) = fst K Δ[0] ≫ SSet.ι₁ := by
    intro K
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.stdSimplex.δ_zero_eq_const,
      SSet.comp_const, SSet.comp_const]
  have sq : CommSq top (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ((MonoidalClosed.pre f).app W)
      (curry H.h) := by
    refine ⟨SSet.boundary.hom_ext (fun i => ?_)⟩
    fin_cases i
    · change SSet.boundary.ι (0 : Fin 2) ≫ top ≫ _ = SSet.boundary.ι (0 : Fin 2) ≫ _ ≫ _
      rw [reassoc_of% htop₀, SSet.boundary.ι_ι_assoc, curry_pre_app, ← curry_natural_left,
        hδ₀, Category.assoc, H.h₁]
      congr 1
    · change SSet.boundary.ι (1 : Fin 2) ≫ top ≫ _ = SSet.boundary.ι (1 : Fin 2) ≫ _ ≫ _
      rw [reassoc_of% htop₁, SSet.boundary.ι_ι_assoc, curry_pre_app, ← curry_natural_left,
        hδ₁, Category.assoc, H.h₀]
      congr 1
  have hin : ∀ (K : SSet.{u}), (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) =
      lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ K ◁ SSet.stdSimplex.δ (1 : Fin 2) := by
    intro K
    rw [hδ₁, lift_fst_assoc, Category.id_comp]
  have hin' : ∀ (K : SSet.{u}), (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) =
      lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ K ◁ SSet.stdSimplex.δ (0 : Fin 2) := by
    intro K
    rw [hδ₀, lift_fst_assoc, Category.id_comp]
  refine ⟨{ h := uncurry sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · change SSet.ι₀ ≫ uncurry sq.lift = g
    rw [hin, Category.assoc, ← uncurry_natural_left, ← SSet.boundary.ι_ι, Category.assoc,
      sq.fac_left, htop₁, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · change SSet.ι₁ ≫ uncurry sq.lift = g'
    rw [hin', Category.assoc, ← uncurry_natural_left, ← SSet.boundary.ι_ι, Category.assoc,
      sq.fac_left, htop₀, uncurry_curry, lift_fst_assoc, Category.id_comp]
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- Precomposition with an anodyne extension is a bijection on homotopy classes of maps into a
Kan complex. -/
theorem HomotopyClass.precomp_bijective_of_anodyneExtensions {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) (W : SSet.{u}) [SSet.KanComplex W] :
    Function.Bijective (HomotopyClass.precomp f W) := by
  -- extensions of homotopic maps are homotopic, so extension is well defined on classes
  have key : ∀ (k k' : X ⟶ W), Nonempty (SSet.Homotopy k k') → ∀ (g g' : Y ⟶ W),
      f ≫ g = k → f ≫ g' = k' → HomotopyClass.mk g = HomotopyClass.mk g' := by
    rintro k k' ⟨H⟩ g g' rfl rfl
    obtain ⟨G⟩ := nonempty_homotopy_of_anodyneExtensions hf H
    exact HomotopyClass.mk_eq_of_homotopy G
  let ext : (X ⟶ W) → (Y ⟶ W) := fun k => (exists_extension_of_anodyneExtensions hf k).choose
  have hext : ∀ k, f ≫ ext k = k :=
    fun k => (exists_extension_of_anodyneExtensions hf k).choose_spec
  let s : HomotopyClass X W → HomotopyClass Y W :=
    Quot.lift (fun k => HomotopyClass.mk (ext k))
      (fun k k' h => key k k' h _ _ (hext k) (hext k'))
  refine Function.bijective_iff_has_inverse.2 ⟨s, ?_, ?_⟩
  · intro c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    exact key (f ≫ g) (f ≫ g) ⟨SSet.RelativeMorphism.Homotopy.refl _⟩ _ _ (hext _) rfl
  · intro c
    obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    change HomotopyClass.mk (f ≫ ext k) = HomotopyClass.mk k
    rw [hext]

/-! ### Simplicial sets without vertices -/

/-! ### Maps into standard simplices -/

/-! ### The boundary of the standard 2-simplex is rigid -/

/-! ### An anodyne extension without a homotopy inverse -/

end HigherCat
