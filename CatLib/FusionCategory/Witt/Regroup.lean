/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:19:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SimplePairs
public import CatLib.FusionCategory.BraidedEmbedding

/-! # Symmetry and reassociation of complementary braided embeddings

For `X ⊠ Y ≃ U` and `U ⊠ Z ≃ V`, take the complementary subcategory
`T = X′` in `V`. The two factors `Y` and `Z` embed into `T`. A centralizing
test on simple pairs in `U` identifies `Z` with the full centralizer of `Y`
inside `T`. This realizes associativity with the original target category `V`.

See Müger, *On the structure of modular categories*, Theorem 4.2.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace Witt.Product
universe u
variable {k : Type u} [Field k] {X Y Z U V : Model k} (p : Product X Y U)

/-- The left factor `X ↪ U`. -/
abbrev leftEmbedding : LinearBraidedEmbedding k X.C U.C := { F := p.F, ff := p.ff }

/-- The right factor `Y ↪ U`. -/
abbrev rightEmbedding : LinearBraidedEmbedding k Y.C U.C := { F := p.G, ff := p.gg }

variable [IsAlgClosed k] [CharZero k]

/-- By double centralization `im(G)′ = im(F)`, so the two factors can be exchanged. -/
def swap : Product Y X U where
  F := p.G
  G := p.F
  ff := p.gg
  gg := p.ff
  centralizer W := by
    let := FiniteAbelianCategory.finite_simples (k := k) (C := U.C)
    let := Fintype.ofFinite (SimpleClass U.C)
    have h := FusionImage.centralizer_eq k p.F p.ff p.G p.gg p.centralizer
    rw [← p.rightEmbedding.centralizer_mem W, ← FusionImage.property k p.F p.ff W]
    change _ ↔ (FusionImage.classes k p.G p.gg).centralizer.property W
    rw [← h, ClosedSimpleClasses.doubleCentralizer_of_ambient_nondegenerate _ U.nd]

include p in
/-- A monoidal image of `U` centralizes `W` iff the two factor images do.
It suffices to test the pairs of simple objects `F(i) ⊗ G(j)`. -/
theorem centralizes_comp_iff {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D] [HasFiniteBiproducts D]
    (H : U.C ⥤ D) [H.Additive] [H.Monoidal] (W : D) :
    (∀ A, Centralizes (H.obj A) W) ↔
      (∀ B, Centralizes (H.obj (p.F.obj B)) W) ∧ (∀ B, Centralizes (H.obj (p.G.obj B)) W) := by
  refine ⟨fun h => ⟨fun V => h _, fun V => h _⟩, ?_⟩
  rintro ⟨h₁,h₂⟩ A
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k A
  obtain ⟨a,s⟩ := p.simplePairs
  let L (i : Fin n) := (v i).rep
  have hs (i : SimpleClass U.C) : Centralizes W (H.obj i.rep) := by
    obtain ⟨⟨b,c⟩,rfl⟩ := a.surjective i
    let t := H.mapIso (s b c) ≪≫ (Functor.Monoidal.μIso H _ _).symm
    exact ((h₁ b.rep).tensor_left (h₂ c.rep)).symm.of_mono_right t.hom
  let t := H.mapIso e ≪≫ H.mapBiproduct L
  exact ((Centralizes.biproduct_right (H.obj ∘ L) (fun i => hs (v i))).of_mono_right t.hom).symm

include p in
/-- Regroup `(X ⊠ Y) ⊠ Z` as `X ⊠ (Y ⊠ Z)` in the same ambient category.
The intermediate model consists of the objects of `V` centralizing `X`. -/
theorem regroup (q : Product U Z V) :
    ∃ T : Model k, Nonempty (Product Y Z T) ∧ Nonempty (Product X T V) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := V.C)
  let := Fintype.ofFinite (SimpleClass V.C)
  let f := p.leftEmbedding.trans q.leftEmbedding
  let g := p.rightEmbedding.trans q.leftEmbedding
  let h := q.rightEmbedding
  let S := (FusionImage.classes k f.F f.ff).centralizer
  let P := S.property
  let := S.fusionCategory
  let := BraidedFusionCategory.ofExisting k S.Category
  let i : LinearBraidedEmbedding k S.Category V.C :=
    { F := P.ι, ff := Functor.FullyFaithful.ofFullyFaithful P.ι }
  have nd := FusionImage.nondegenerate_complement k f.F f.ff i.F i.ff X.nd V.nd
    f.centralizer_ι_essImage
  let T := ofCategory k S.Category nd
  have hg (B : Y.C) : P (g.F.obj B) := (f.centralizer_mem _).mpr fun A =>
    (q.leftEmbedding.centralizes _ _).mpr ((p.centralizer _).mp (p.G.obj_mem_essImage B) A)
  have hh (C : Z.C) : P (h.F.obj C) := (f.centralizer_mem _).mpr fun A =>
    (q.centralizer _).mp (q.G.obj_mem_essImage C) (p.F.obj A)
  let L := g.restrict P hg
  let M := h.restrict P hh
  refine ⟨T, ⟨{ F := L.F, G := M.F, ff := L.ff, gg := M.ff, centralizer := ?_ }⟩,
    ⟨{ F := f.F, G := i.F, ff := f.ff, gg := i.ff, centralizer := f.centralizer_ι_essImage }⟩⟩
  intro W
  change M.F.essImage W ↔ ∀ B, Centralizes (L.F.obj B) W
  rw [show M.F.essImage W ↔ q.G.essImage W.obj from h.restrict_essImage P hh W,
    q.centralizer, p.centralizes_comp_iff q.F W.obj]
  have hx : ∀ B, Centralizes (q.F.obj (p.F.obj B)) W.obj :=
    (f.centralizer_mem W.obj).mp W.property
  rw [and_iff_right hx]
  exact forall_congr' fun B => centralizes_map_iff P.ι (L.F.obj B) W

/-- Existence of a factorization of `V` into `X,Y,Z` does not depend on the parentheses. -/
theorem regroup_iff (X Y Z V : Model k) :
    (∃ U : Model k, Nonempty (Product X Y U) ∧ Nonempty (Product U Z V)) ↔
    (∃ T : Model k, Nonempty (Product Y Z T) ∧ Nonempty (Product X T V)) := by
  constructor
  · rintro ⟨U,⟨a⟩,⟨b⟩⟩
    exact a.regroup b
  · rintro ⟨T,⟨a⟩,⟨b⟩⟩
    obtain ⟨U,⟨c⟩,⟨d⟩⟩ := a.swap.regroup b.swap
    exact ⟨U,⟨c.swap⟩,⟨d.swap⟩⟩

end Witt.Product
end CatLib
