/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:41:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentBimodule
public import CatLib.TensorCategory.Extension.Homogeneous

/-! # Coherence of the multiplication of homogeneous components

The maps `C_g × C_h ⥤ C_{gh}` have unit the regular category `C₁`.
Their two iterates on triples are naturally isomorphic in the component
`C_{g(hl)}`. The triangle and pentagon are checked in `C` along the
faithful inclusions, which remove the transports between equal degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

/-- Multiplication with an explicitly chosen output degree. Reindexing
changes only the proof of support, leaving each object and morphism intact. -/
abbrev balancedTensorTo {g h l : G} (e : g*h = l) :=
  RestrictedTensor.balanced (γ.component k C 1) (γ.component k C g)
    (γ.component k C h) (γ.component k C l)
    (fun hm hn => e ▸ γ.tensor_support hm hn)

/-- Tensoring on the left by the neutral unit acts as the identity on `C_g`. -/
def componentLeftUnitor (g : G) :
    (γ.balancedTensorTo (one_mul g)).second (𝟙_ (γ.Component 1)) ≅ 𝟭 (γ.Component g) :=
  NatIso.ofComponents (fun m => (γ.component k C g).isoMk (λ_ m.obj)) (by
    intro m m' f
    apply ObjectProperty.hom_ext
    change (𝟙 (𝟙_ C) ⊗ₘ f.hom) ≫ (λ_ m'.obj).hom = (λ_ m.obj).hom ≫ f.hom
    rw [id_tensorHom, leftUnitor_naturality])

/-- Tensoring on the right by the neutral unit acts as the identity on `C_g`. -/
def componentRightUnitor (g : G) :
    (γ.balancedTensorTo (mul_one g)).first (𝟙_ (γ.Component 1)) ≅ 𝟭 (γ.Component g) :=
  NatIso.ofComponents (fun m => (γ.component k C g).isoMk (ρ_ m.obj)) (by
    intro m m' f
    apply ObjectProperty.hom_ext
    change (f.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ m'.obj).hom = (ρ_ m.obj).hom ≫ f.hom
    rw [tensorHom_id, rightUnitor_naturality])

/-- The composite `(m,n,p) ↦ (m ⊗ n) ⊗ p`, reindexed by `(gh)l = g(hl)`. -/
def componentTripleLeft (g h l : G) :
    γ.Component g × γ.Component h × γ.Component l ⥤ γ.Component (g*(h*l)) :=
  let xy : γ.Component g × γ.Component h × γ.Component l ⥤ γ.Component (g*h) :=
    (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _) ⋙
      (γ.balancedTensor g h).toFunctor
  xy.prod' (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
    (γ.balancedTensorTo (mul_assoc g h l)).toFunctor

/-- The composite `(m,n,p) ↦ m ⊗ (n ⊗ p)`. -/
def componentTripleRight (g h l : G) :
    γ.Component g × γ.Component h × γ.Component l ⥤ γ.Component (g*(h*l)) :=
  (𝟭 (γ.Component g)).prod (γ.balancedTensor h l).toFunctor ⋙ (γ.balancedTensor g (h*l)).toFunctor

/-- The associator is an isomorphism of functors into the single component
`C_{g(hl)}`, natural jointly in all three variables. -/
def componentAssociator (g h l : G) :
    γ.componentTripleLeft g h l ≅ γ.componentTripleRight g h l :=
  NatIso.ofComponents (fun z => (γ.component k C (g*(h*l))).isoMk
    (α_ z.1.obj z.2.1.obj z.2.2.obj)) (fun f => ObjectProperty.hom_ext _
      (associator_naturality f.1.hom f.2.1.hom f.2.2.hom))

variable {g h l t : G}

/-- Multiplication of individual homogeneous objects. -/
abbrev componentMul (m : γ.Component g) (n : γ.Component h) : γ.Component (g*h) :=
  (γ.balancedTensor g h).toFunctor.obj (m,n)

/-- The associator at a triple, viewed through the full inclusion of
`C_{g(hl)}` in `C` to make the degree transports invisible. -/
abbrev componentAssoc (m : γ.Component g) (n : γ.Component h) (p : γ.Component l) :
    (m.obj ⊗ n.obj) ⊗ p.obj ≅ m.obj ⊗ n.obj ⊗ p.obj :=
  (γ.component k C (g*(h*l))).ι.mapIso ((γ.componentAssociator g h l).app (m,n,p))

/-- The unit constraints agree with reassociation at the neutral unit. -/
theorem component_triangle (m : γ.Component g) (n : γ.Component h) :
    (γ.componentAssoc m (𝟙_ (γ.Component 1)) n).hom ≫
      m.obj ◁ ((γ.componentLeftUnitor h).hom.app n).hom =
      ((γ.componentRightUnitor g).hom.app m).hom ▷ n.obj :=
  triangle m.obj n.obj

/-- The two paths from `((m ⊗ n) ⊗ p) ⊗ q` to `m ⊗ (n ⊗ (p ⊗ q))`
agree for the balanced multiplications. -/
theorem component_pentagon (m : γ.Component g) (n : γ.Component h)
    (p : γ.Component l) (q : γ.Component t) :
    (γ.componentAssoc m n p).hom ▷ q.obj ≫
        (γ.componentAssoc m (γ.componentMul n p) q).hom ≫
        m.obj ◁ (γ.componentAssoc n p q).hom =
      (γ.componentAssoc (γ.componentMul m n) p q).hom ≫
        (γ.componentAssoc m n (γ.componentMul p q)).hom :=
  pentagon m.obj n.obj p.obj q.obj

end CatLib.FusionGrading
