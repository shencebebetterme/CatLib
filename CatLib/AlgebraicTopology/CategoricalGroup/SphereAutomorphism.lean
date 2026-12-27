/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Reindex
public import CatLib.AlgebraicTopology.CategoricalGroup.FundamentalGroup

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

variable {v : D.Simplex (Fin 1)}

section
variable {E : C} (t f : S.Pairing E E E)

/-- Divide two products of the vertex object, in the order corresponding
to composition in its automorphism group. -/
def sphereAut : Aut E :=
  letI := S.group.groupoid
  Aut.of ((asIso (S.hom f)).symm ≪≫ asIso (S.hom t))

@[reassoc] theorem sphereAut_hom :
    S.hom f ≫ (sphereAut t f).asIso.hom = S.hom t := by
  have := S.group.groupoid
  simp [sphereAut]

theorem exists_sphereAut_eq (g : Aut E) :
    ∃ f : S.Pairing E E E, sphereAut t f = g := by
  have := S.group.groupoid
  obtain ⟨f,hf⟩ := S.onto (S.hom t ≫ g.asIso.inv)
  refine ⟨f, Aut.ext (Iso.ext ((cancel_epi (S.hom f)).mp ?_))⟩
  rw [sphereAut_hom, hf, Category.assoc, g.asIso.inv_hom_id, Category.comp_id]

theorem nonempty_cell_of_sphereAut_eq_one (a₀ : S.Cell t t t t)
    (h : sphereAut t f = 1) : Nonempty (S.Cell f t t t) := by
  have ht := sphereAut_hom t f
  rw [h, Aut.one_asIso, Iso.refl_hom, Category.comp_id] at ht
  rw [S.square, ht]
  exact (S.square _ _ _ _).mp ⟨a₀⟩

variable {t f}

theorem sphereAut_mul {g h : S.Pairing E E E} (a₀ : S.Cell t t t t)
    (ht : ∀ u : Aut E, S.hom t ≫ u.asIso.hom = u.asIso.hom ▷ E ≫ S.hom t) (a : S.Cell f g t h) :
    sphereAut t f * sphereAut t g = sphereAut t h := by
  have := S.group.groupoid
  have H := (S.square _ _ _ _).mp (Nonempty.intro a)
  refine Aut.ext (Iso.ext ((cancel_epi (S.hom f ▷ E ≫ S.hom g)).mp ?_))
  rw [Aut.mul_asIso, Iso.trans_hom, Category.assoc, sphereAut_hom_assoc, ht, ← Category.assoc,
    ← comp_whiskerRight, sphereAut_hom, H, Category.assoc, Category.assoc,
    sphereAut_hom]
  exact (S.square _ _ _ _).mp ⟨a₀⟩

theorem sphereAut_castComposite_mul {L₀ : S.Pairing E E E}
    (ht : ∀ u : Aut E, S.hom L₀ ≫ u.asIso.hom = u.asIso.hom ▷ E ≫ S.hom L₀)
    (a₀ : S.Cell L₀ L₀ L₀ L₀) {M₁ M₂ M₃ MP MQ T : C}
    {cP : S.Pairing M₁ M₂ MP}
    {cX : S.Pairing MP M₃ T}
    {cQ : S.Pairing M₂ M₃ MQ}
    {cY : S.Pairing M₁ MQ T}
    (e₁ : M₁ = E) (e₂ : M₂ = E) (e₃ : M₃ = E) (e₄ : MP = E) (e₅ : MQ = E) (e₆ : T = E)
    (hQ : HEq cQ L₀) (a : S.Cell cP cX cQ cY) :
    sphereAut L₀ (castComposite e₁ e₂ e₄ cP) *
        sphereAut L₀ (castComposite e₄ e₃ e₆ cX) =
      sphereAut L₀ (castComposite e₁ e₅ e₆ cY) := by
  subst e₁ e₂ e₃ e₄ e₅ e₆
  obtain rfl := eq_of_heq hQ
  exact sphereAut_mul a₀ ht a

end

/-- The edge of a sphere in dimension two or more is the edge of the vertex. -/
theorem edge_of_face {n : ℕ} {x : D.Simplex (Fin (n + 2))} {i : Fin (n + 2)}
    (h : x.face i = Simplex.const v _) (a b : Fin (n + 1)) (p : a ≤ b) :
    x.edge ((SimplexCategory.δ i).toOrderHom a) ((SimplexCategory.δ i).toOrderHom b)
      ((SimplexCategory.δ i).toOrderHom.monotone p) = v.edge 0 0 le_rfl :=
  Simplex.edge_congr h p


theorem vertex_naturality (v : D.Simplex (Fin 1)) (u : Aut (v.edge 0 0 le_rfl)) :
    S.hom (v.triangle (le_refl 0) le_rfl) ≫ u.asIso.hom =
      u.asIso.hom ▷ v.edge 0 0 le_rfl ≫ S.hom (v.triangle (le_refl 0) le_rfl) := by
  have h := v.toFrame.unitEdgeLeft_unitIso 0
  rw [unitEdgeLeft_self] at h
  change _ = S.hom (v.triangle (le_refl 0) le_rfl) at h
  rw [← h, whiskerRight_comp_unitEdgeRight]

/-- Identify a triangular sphere with an automorphism of its vertex. -/
def triangleValue {x : D.Simplex (Fin 3)} (hx : x.IsSphere v) : Aut (v.edge 0 0 le_rfl) :=
  sphereAut (v.triangle (le_refl 0) (le_refl 0))
    (castComposite (edge_of_face (hx 2) 0 1 (by decide))
      (edge_of_face (hx 0) 0 1 (by decide)) (edge_of_face (hx 1) 0 1 (by decide))
      (x.triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)))

/-- On a 3-simplex with degenerate first face the automorphisms multiply. -/
theorem triangleValue_mul {y : D.Simplex (Fin 4)}
    (h₀ : y.face 0 = Simplex.const v _) (h₁ : (y.face 1).IsSphere v)
    (h₂ : (y.face 2).IsSphere v) (h₃ : (y.face 3).IsSphere v) :
    triangleValue h₃ * triangleValue h₁ = triangleValue h₂ :=
  sphereAut_castComposite_mul (vertex_naturality v) (v.tetrahedron (le_refl 0) (le_refl 0) (le_refl 0))
    (cQ := y.triangle (i := 1) (j := 2) (l := 3) (by decide) (by decide))
    (edge_of_face (h₃ 2) 0 1 (by decide)) (edge_of_face (h₃ 0) 0 1 (by decide))
    (edge_of_face (h₁ 0) 0 1 (by decide)) (edge_of_face (h₃ 1) 0 1 (by decide))
    (edge_of_face h₀ 0 2 (by decide)) (edge_of_face (h₁ 1) 0 1 (by decide))
    (PartialSimplex.heq_triangle h₀ (i := 0) (j := 1) (l := 2) (by decide) (by decide))
    (y.tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))
end Pentagon
end CatLib.CategoricalGroup
