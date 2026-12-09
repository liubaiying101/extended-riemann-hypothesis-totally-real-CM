module

public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper1
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper5
import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper4
import Lib.General.Groups.RationalGL2.DonkinFFT
import Mathlib.Tactic.Ext

/-!
# Helper part 6 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

/-- **BS2 Proposition 7.10** (`BS2` L707–713): `H⁰(B, R_poly) = A = A₀[d_τ : τ ∈ B₀]`. -/
theorem borelInvariants_rPoly_eq (r : ℕ) (B₀ : Finset (Fin r)) (f : rPolyRing R₀ r B₀) :
    (f : rPolyBMod ℤ R₀ r B₀) ∈ borelFixed ℤ (rPolyBMod ℤ R₀ r B₀) ↔
      f ∈ rPolySubalgebraA R₀ B₀ := by
  constructor
  · intro hf
    let m₀ := B₀.card
    let e : Fin m₀ ↪ Fin r := (B₀.orderIsoOfFin rfl).toEquiv.toEmbedding.trans
      (Function.Embedding.subtype _)
    have he_map : Finset.univ.map e = B₀ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (B₀.orderIsoOfFin rfl i).2,
        fun hx ↦ ⟨(B₀.orderIsoOfFin rfl).symm ⟨x, hx⟩,
          congrArg Subtype.val ((B₀.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩⟩
    let f' : borelFixed ℤ (rPolyBMod ℤ R₀ r (Finset.univ.map e)) :=
      rPolyBMod_eqToIso_fixed ℤ R₀ he_map.symm ⟨(f : rPolyBMod ℤ R₀ r B₀), hf⟩
    have hy := borelCup_rPoly_surjective R₀ e Finset.univ 0 ((h0TwistZeroIso ℤ _).inv.hom f')
    let Φ := rPolyPhi ℤ R₀ he_map.symm
    have hΦ_gen : Φ ((h0TwistZeroIso ℤ _).inv.hom f') ∈ rPolySubalgebraA R₀ B₀ := by
      have hle : AddSubgroup.closure
          { z | ∃ (c : borelCohomology ℤ (bTwist ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) 0) 0)
                  (a : gl2Fixed ℤ (matrixCoordExtObj ℤ R₀ r)),
              z = ((borelCohomologyFunctor ℤ 0).map
                (bTwistMap ℤ (rPolyEmb R₀ ℤ e Finset.univ ≫
                  rPolyMulInv R₀ ℤ (Finset.univ.map e) a) 0)).hom c } ≤
          (rPolySubalgebraA R₀ B₀).toSubring.toAddSubgroup.comap Φ := by
        refine (AddSubgroup.closure_le _).mpr ?_
        rintro _ ⟨c, a, rfl⟩
        let a' : matrixCoordRing R₀ r := a.1
        let c₀ : rPolyRing R₀ m₀ Finset.univ := ((h0TwistZeroIso ℤ _).hom.hom c).1
        have hc₀ : (c₀ : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
            borelFixed ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) := ((h0TwistZeroIso ℤ _).hom.hom c).2
        have hc_adj := (borelInvariants_rPoly_univ_eq R₀ m₀ c₀).mp hc₀
        have ha_td : a' ∈ traceDetSubalgebra R₀ r :=
          (gl2Invariants_matrixCoordExtRing_eq_traceDet R₀ r a').mp a.2
        have ha_mem : rPolyMk R₀ B₀ a' ∈ rPolySubalgebraA R₀ B₀ :=
          Algebra.subset_adjoin (Or.inl ⟨a', ha_td, rfl⟩)
        let ψ : rPolyRing R₀ m₀ Finset.univ →ₐ[R₀] rPolyRing R₀ r B₀ :=
          Ideal.Quotient.liftₐ (bIdeal R₀ Finset.univ)
            ((rPolyMk R₀ B₀).comp (matrixCoordEmbAlgHom R₀ e))
            (fun x hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (by
              refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
                (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
                (fun g y _ hy ↦ by
                  change matrixCoordEmbAlgHom R₀ e (g * y) ∈ _
                  rw [map_mul]; exact Ideal.mul_mem_left _ _ hy) hx
              rcases hy with ⟨τ, _, rfl⟩
              exact Ideal.subset_span ⟨e τ, he_map ▸ Finset.mem_map_of_mem e (Finset.mem_univ τ),
                by show MvPolynomial.X (e τ, 0, 1) = matrixCoordEmbAlgHom R₀ e (MvPolynomial.X (τ, 0, 1)); simp [matrixCoordEmbAlgHom]⟩))
        have hψ_mk : ∀ q : matrixCoordRing R₀ m₀,
            ψ (rPolyMk R₀ Finset.univ q) = rPolyMk R₀ B₀ (matrixCoordEmbAlgHom R₀ e q) :=
          fun _ ↦ rfl
        have hψ_mem : ψ c₀ ∈ rPolySubalgebraA R₀ B₀ := by
          have hsub : Algebra.adjoin R₀
              (Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matA R₀ τ)) ∪
                Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matD R₀ τ))) ≤
              (rPolySubalgebraA R₀ B₀).comap ψ := by
            refine Algebra.adjoin_le ?_
            rintro _ (⟨τ, rfl⟩ | ⟨τ, rfl⟩)
            · rw [SetLike.mem_coe, Subalgebra.mem_comap, hψ_mk]
              have hA_emb : matrixCoordEmbAlgHom R₀ e (matA R₀ τ) = matA R₀ (e τ) := by
                simp [matrixCoordEmbAlgHom, matA]
              rw [hA_emb]
              have htr : matTrWord R₀ [e τ] = matA R₀ (e τ) + matD R₀ (e τ) := by
                simp [matTrWord, coordMat, matA, matD, Matrix.trace_fin_two]
              have htr_mem : rPolyMk R₀ B₀ (matTrWord R₀ [e τ]) ∈ rPolySubalgebraA R₀ B₀ :=
                Algebra.subset_adjoin (Or.inl ⟨matTrWord R₀ [e τ],
                  Algebra.subset_adjoin (Or.inr ⟨[e τ], rfl⟩), rfl⟩)
              have hd_mem : rPolyMk R₀ B₀ (matD R₀ (e τ)) ∈ rPolySubalgebraA R₀ B₀ :=
                Algebra.subset_adjoin (Or.inr ⟨e τ,
                  he_map ▸ Finset.mem_map_of_mem e (Finset.mem_univ τ), rfl⟩)
              have hsub_eq : rPolyMk R₀ B₀ (matA R₀ (e τ)) =
                  rPolyMk R₀ B₀ (matTrWord R₀ [e τ]) - rPolyMk R₀ B₀ (matD R₀ (e τ)) := by
                rw [htr, map_add, add_sub_cancel_right]
              rw [hsub_eq]; exact Subalgebra.sub_mem _ htr_mem hd_mem
            · rw [SetLike.mem_coe, Subalgebra.mem_comap, hψ_mk]
              have hD_emb : matrixCoordEmbAlgHom R₀ e (matD R₀ τ) = matD R₀ (e τ) := by
                simp [matrixCoordEmbAlgHom, matD]
              rw [hD_emb]
              exact Algebra.subset_adjoin (Or.inr ⟨e τ,
                he_map ▸ Finset.mem_map_of_mem e (Finset.mem_univ τ), rfl⟩)
          exact hsub hc_adj
        have hval : Φ (((borelCohomologyFunctor ℤ 0).map (bTwistMap ℤ
            (rPolyEmb R₀ ℤ e Finset.univ ≫ rPolyMulInv R₀ ℤ (Finset.univ.map e) a) 0)).hom c) =
            rPolyMk R₀ B₀ a' * ψ c₀ := by
          dsimp only [Φ]
          rw [rPolyPhi_eq_inv_fixedMap]
          obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective c₀
          have hc₀_eq : ((h0TwistZeroIso ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ)).hom c).1 =
              (rPolyMk R₀ Finset.univ p : rPolyBMod ℤ R₀ m₀ Finset.univ) := hp.symm
          have hp' : c₀ = rPolyMk R₀ Finset.univ p := hp.symm
          rw [hc₀_eq, hp', hψ_mk]
          change (eqToIso (congrArg (rPolyBMod ℤ R₀ r) he_map.symm)).inv
              (rPolyMk R₀ (Finset.univ.map e) (a' * matrixCoordEmbAlgHom R₀ e p)) =
            rPolyMk R₀ B₀ a' * rPolyMk R₀ B₀ (matrixCoordEmbAlgHom R₀ e p)
          rw [rPolyBMod_eqToIso_inv_mk ℤ R₀ he_map.symm, map_mul]
        exact (AddSubgroup.mem_comap).mpr (hval ▸ Subalgebra.mul_mem _ ha_mem hψ_mem)
      exact (AddSubgroup.mem_comap).mp (hle hy)
    have hf_eq : Φ ((h0TwistZeroIso ℤ _).inv.hom f') = f :=
      rPolyPhi_apply_inv ℤ R₀ he_map.symm f hf
    rwa [hf_eq] at hΦ_gen
  · intro hf
    refine mem_borelFixed_rPoly_adjoin ℤ R₀ B₀ (fun x hx ↦ ?_) hf
    rcases hx with ⟨p, hp, rfl⟩ | ⟨τ, hτ, rfl⟩
    · exact rPolyMk_mem_borelFixed_of_gl2Fixed ℤ R₀ B₀
        ((gl2Invariants_matrixCoordExtRing_eq_traceDet R₀ r p).mpr hp)
    · exact (rPolyMk_matAD_mem_borelFixed ℤ R₀ hτ).2

end

end BorelInvariantsRPolyHelper

end RationalGL2
