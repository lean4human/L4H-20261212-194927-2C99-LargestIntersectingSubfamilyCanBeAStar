import Target
import Chvatal.Main

open scoped Classical

private noncomputable def Chvatal.asFinsets {X : Type} [Fintype X]
    (F : Set (Set X)) : Chvatal.Family X :=
  Finset.univ.filter fun s => (s : Set X) ∈ F

private theorem Chvatal.mem_asFinsets {X : Type} [Fintype X]
    {F : Set (Set X)} {s : Finset X} :
    s ∈ Chvatal.asFinsets F ↔ (s : Set X) ∈ F := by
  simp [Chvatal.asFinsets]

private theorem Chvatal.card_asFinsets {X : Type} [Fintype X]
    (F : Set (Set X)) :
    (↑(Chvatal.asFinsets F).card : Cardinal) = Cardinal.mk ↥F := by
  have e : ↥(Chvatal.asFinsets F) ≃ ↥F :=
    Equiv.subtypeEquiv Fintype.finsetEquivSet fun _ => Chvatal.mem_asFinsets
  simpa only [Cardinal.mk_fintype ↥(Chvatal.asFinsets F), Fintype.card_coe] using
    Cardinal.mk_congr e

private theorem Chvatal.star_asFinsets {X : Type} [Fintype X]
    (F : Set (Set X)) (x : X) :
    (Chvatal.asFinsets F).star x = Chvatal.asFinsets {A | A ∈ F ∧ x ∈ A} := by
  ext s
  simp only [Chvatal.Family.mem_star, Chvatal.mem_asFinsets, Set.mem_setOf_eq, Finset.mem_coe]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro X _ _ F hF
  have hD : (Chvatal.asFinsets F).IsHereditary := by
    intro s t hst ht
    exact Chvatal.mem_asFinsets.mpr (hF (Finset.coe_subset.mpr hst)
      (Chvatal.mem_asFinsets.mp ht))
  obtain ⟨x, _, hx⟩ := Chvatal.exists_largest_intersecting_star hD
  refine ⟨x, ?_⟩
  intro G hGF hG
  have hsub : Chvatal.asFinsets G ⊆ Chvatal.asFinsets F := by
    intro s hs
    exact Chvatal.mem_asFinsets.mpr (hGF (Chvatal.mem_asFinsets.mp hs))
  have hinter : (Chvatal.asFinsets G).IsIntersecting := by
    intro s hs t ht hdisj
    obtain ⟨y, hy, hy'⟩ := hG (↑s) (Chvatal.mem_asFinsets.mp hs)
      (↑t) (Chvatal.mem_asFinsets.mp ht)
    exact Finset.disjoint_left.mp hdisj (Finset.mem_coe.mp hy) (Finset.mem_coe.mp hy')
  have h := hx (Chvatal.asFinsets G) hsub hinter
  rw [Chvatal.star_asFinsets] at h
  rw [← Chvatal.card_asFinsets G, ← Chvatal.card_asFinsets {A | A ∈ F ∧ x ∈ A}]
  exact_mod_cast h
