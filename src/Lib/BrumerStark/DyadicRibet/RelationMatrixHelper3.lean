module

public import Lib.BrumerStark.DyadicRibet.ModuleSetup
import Lib.BrumerStark.DyadicRibet.RelationMatrixHelper2
import Mathlib.Tactic.Lemma

/-!
# Helper part 3 for `RelationMatrix`: Elementary Relations Generating `ker π`
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.RelationMatrixHelper

section ElementaryRelations

variable (S : RibetInput) {k s : ℕ} (g₀ : Fin k → S.𝒢) (placeEquiv : Fin s ≃ OtherPlace S)

def elemRelI : Set (Fin k ⊕ Fin s → S.𝕋) :=
  { c | (∀ v, c (Sum.inr v) = 0) ∧ ∑ i : Fin k, c (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) = 0 }

def elemRelII : Set (Fin k ⊕ Fin s → S.𝕋) :=
  { c | (∀ v, c (Sum.inr v) = 0) ∧ ∃ i j : Fin k,
      (ribetDeltaGen S.ρ S.ψ (g₀ i) +
        (((S.ψ (g₀ i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g₀ i) : S.𝕋ˣ) : S.𝕋)) •
          (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) *
        ribetDeltaGen S.ρ S.ψ (g₀ j) =
      ∑ l : Fin k, c (Sum.inl l) • ribetDeltaGen S.ρ S.ψ (g₀ l) }

def elemRelIII : Set (Fin k ⊕ Fin s → S.𝕋) :=
  { c | (∀ v, c (Sum.inr v) = 0) ∧ ∃ σ ∈ S.𝒢v S.v₀,
      ∑ i : Fin k, c (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) = ribetDeltaGen S.ρ S.ψ σ }

def elemRelL : Set (Fin k ⊕ Fin s → S.𝕋) :=
  { c | ∃ (v : Fin s) (σ : S.𝒢), σ ∈ S.𝒢v (placeEquiv v).1 ∧
      (∀ w : Fin s, c (Sum.inr w) = if w = v then ((S.ψ σ : S.𝕋ˣ) : S.𝕋) - ((S.χ σ : S.𝕋ˣ) : S.𝕋) else 0) ∧
      ∑ i : Fin k, c (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i) = ribetDeltaGen S.ρ S.ψ σ }

def elemRelSet : Set (Fin k ⊕ Fin s → S.𝕋) :=
  elemRelI S g₀ ∪ elemRelII S g₀ ∪ elemRelIII S g₀ ∪ elemRelL S g₀ placeEquiv

lemma mem_I_of_elemRel_det
    (hspanΨ : Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.ψ (g₀ i)) = ribetDelta S.ρ S.ψ)
    (hspanΧ : Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.χ (g₀ i)) = ribetDelta S.ρ S.χ)
    (hM : ∀ M₀ : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) S.𝕋,
      (∀ a, M₀ a ∈ elemRelSet S g₀ placeEquiv) → M₀.det ∈ S.I) :
    ∀ x : S.𝕋, MemFittingIdealZero S.𝕋 (NMod S) x → x ∈ S.I := by
  classical
  have : Module.Finite S.𝕋 (NMod S) := finite_NMod S
  let genΨ : Fin k → ribetDelta S.ρ S.ψ := fun i ↦
    ⟨ribetDeltaGen S.ρ S.ψ (g₀ i), Submodule.subset_span ⟨g₀ i, rfl⟩⟩
  let π : (Fin k ⊕ Fin s → S.𝕋) →ₗ[S.𝕋] NMod S :=
    { toFun := fun c ↦
        (∑ i : Fin k, c (Sum.inl i) • ribetLam S (genΨ i)) +
        (∑ v : Fin s, c (Sum.inr v) • ribetY S (placeEquiv v).1)
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          mul_smul] }
  have hsum_lam : ∀ f : Fin k → S.𝕋,
      ∑ i : Fin k, f i • ribetLam S (genΨ i) =
        (relSubmoduleQ S).mkQ (Submodule.Quotient.mk (∑ i : Fin k, f i • genΨ i), 0) := fun f ↦ by
    simp_rw [← map_smul, ← map_sum]; rfl
  have hsum_y : ∀ f : Fin s → S.𝕋,
      ∑ v : Fin s, f v • ribetY S (placeEquiv v).1 =
        (relSubmoduleQ S).mkQ (0, fun w : OtherPlace S ↦ f (placeEquiv.symm w)) := fun f ↦ by
    have hterm : ∀ v : Fin s, f v • ribetY S (placeEquiv v).1 =
        (relSubmoduleQ S).mkQ (0, Pi.single (placeEquiv v) (f v)) := fun v ↦ by
      dsimp only [ribetY]
      rw [dite_eq_left (placeEquiv v).2]
      change f v • (relSubmoduleQ S).mkQ (0, Pi.single (placeEquiv v) (1 : S.𝕋)) = _
      rw [← map_smul]
      congr 1; ext1
      · simp
      · ext w; by_cases hw : w = placeEquiv v <;> simp [hw]
    simp_rw [hterm, ← map_sum]
    congr 1; ext1
    · rw [Prod.fst_sum]; simp
    · ext w
      rw [Prod.snd_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single (placeEquiv.symm w)]
      · simp
      · intro v _ hv
        simp [show w ≠ placeEquiv v from fun h ↦ hv (placeEquiv.eq_symm_apply.mpr h.symm)]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hπ_eq : ∀ c : Fin k ⊕ Fin s → S.𝕋,
      π c = (relSubmoduleQ S).mkQ
        (Submodule.Quotient.mk (∑ i : Fin k, c (Sum.inl i) • genΨ i),
          fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) := fun c ↦ by
    change (∑ i : Fin k, c (Sum.inl i) • ribetLam S (genΨ i)) +
      (∑ v : Fin s, c (Sum.inr v) • ribetY S (placeEquiv v).1) = _
    rw [hsum_lam, hsum_y, ← map_add]
    congr 1; ext1 <;> simp
  have hπ_surj : Function.Surjective π := by
    intro z
    obtain ⟨⟨m, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective (relSubmoduleQ S) z
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective (deltaChiMulDeltaPsi S) m
    have hx' : x ∈ Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.ψ (g₀ i)) := by
      rwa [hspanΨ]
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
    refine ⟨fun | Sum.inl i => c i | Sum.inr v => y (placeEquiv v), ?_⟩
    rw [hπ_eq]
    refine congrArg (relSubmoduleQ S).mkQ ?_
    ext1
    · refine congrArg Submodule.Quotient.mk ?_; ext1; simpa [genΨ, Finsupp.sum_fintype] using hc
    · ext w; simp
  let E := elemRelSet S g₀ placeEquiv
  have hker : LinearMap.ker π = Submodule.span S.𝕋 E := by
    apply le_antisymm
    · intro c hc
      have hmemQ : ((Submodule.Quotient.mk (∑ i : Fin k, c (Sum.inl i) • genΨ i),
          fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) : N0 S) ∈ relSubmoduleQ S := by
        rw [LinearMap.mem_ker, hπ_eq] at hc
        exact (Submodule.Quotient.mk_eq_zero (relSubmoduleQ S)).mp hc
      have hliftQ : ∀ z ∈ relSubmoduleQ S, ∃ q ∈ Submodule.span S.𝕋 E,
          (Submodule.Quotient.mk (∑ i : Fin k, q (Sum.inl i) • genΨ i),
            fun w : OtherPlace S ↦ q (Sum.inr (placeEquiv.symm w))) = z := by
        intro z hz
        refine Submodule.span_induction
          (p := fun z _ ↦ ∃ q ∈ Submodule.span S.𝕋 E,
            (Submodule.Quotient.mk (∑ i : Fin k, q (Sum.inl i) • genΨ i),
              fun w : OtherPlace S ↦ q (Sum.inr (placeEquiv.symm w))) = z)
          (fun x hx ↦ ?_)
          ⟨0, Submodule.zero_mem _, by ext1; simp; ext w; rfl⟩
          (fun x y _ _ ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩ ↦ ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, by
            rw [← h1, ← h2]; ext1
            · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; rfl
            · ext w; simp⟩)
          (fun r x _ ⟨q, hq, h1⟩ ↦ ⟨r • q, Submodule.smul_mem _ r hq, by
            rw [← h1]; ext1
            · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]; rfl
            · ext w; simp⟩) hz
        rcases hx with ⟨σ, hσ, rfl⟩ | ⟨v, σ, hσ, rfl⟩
        · have hmem : ribetDeltaGen S.ρ S.ψ σ ∈
              Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.ψ (g₀ i)) := by
            rw [hspanΨ]; exact Submodule.subset_span ⟨σ, rfl⟩
          obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
          let q0 : Fin k ⊕ Fin s → S.𝕋 := fun | Sum.inl i => α i | Sum.inr _ => 0
          have hq0 : q0 ∈ E := Or.inl (Or.inr ⟨fun _ ↦ rfl, σ, hσ, by
            simpa [q0, Finsupp.sum_fintype] using hα⟩)
          refine ⟨(((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) • q0,
            Submodule.smul_mem _ _ (Submodule.subset_span hq0), ?_⟩
          ext1
          · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, kappa0]
            rw [Submodule.Quotient.mk_smul]
            congr 1; congr 1; ext1
            simpa [q0, genΨ, Finsupp.sum_fintype] using hα
          · ext w; simp [q0]
        · have hmem : ribetDeltaGen S.ρ S.ψ σ ∈
              Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.ψ (g₀ i)) := by
            rw [hspanΨ]; exact Submodule.subset_span ⟨σ, rfl⟩
          obtain ⟨α, hα⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
          let v0 : Fin s := placeEquiv.symm v
          let q0 : Fin k ⊕ Fin s → S.𝕋 := fun
            | Sum.inl i => α i
            | Sum.inr w => if w = v0 then ((S.ψ σ : S.𝕋ˣ) : S.𝕋) - ((S.χ σ : S.𝕋ˣ) : S.𝕋) else 0
          have hq0 : q0 ∈ E := Or.inr ⟨v0, σ, by simpa [v0] using hσ, fun _ ↦ rfl, by
            simpa [q0, Finsupp.sum_fintype] using hα⟩
          refine ⟨(((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) • q0,
            Submodule.smul_mem _ _ (Submodule.subset_span hq0), ?_⟩
          ext1
          · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, kappa0]
            rw [Submodule.Quotient.mk_smul]
            congr 1; congr 1; ext1
            simpa [q0, genΨ, Finsupp.sum_fintype] using hα
          · ext w
            simp only [Pi.smul_apply, smul_eq_mul, q0, v0, Equiv.apply_eq_iff_eq, Pi.neg_apply,
              Pi.single_apply]
            by_cases hw : w = v
            · subst hw
              simp only [↓reduceIte, Units.val_mul, mul_sub]
              have hinv : (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) * ((S.ψ σ : S.𝕋ˣ) : S.𝕋) = 1 := by
                exact_mod_cast (S.ψ σ).inv_mul
              rw [hinv, mul_comm (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋)]
              ring
            · simp [hw]
      obtain ⟨q, hq_span, hq_eq⟩ := hliftQ _ hmemQ
      let c' := c - q
      have hc'_inr : ∀ v : Fin s, c' (Sum.inr v) = 0 := fun v ↦ by
        have h2 := congrFun (congrArg Prod.snd hq_eq) (placeEquiv v)
        simp only [Equiv.symm_apply_apply] at h2
        exact sub_eq_zero.mpr h2.symm
      have hc'_mem : (∑ i : Fin k, c' (Sum.inl i) • genΨ i) ∈ deltaChiMulDeltaPsi S := by
        have h1 := congrArg Prod.fst hq_eq
        have hsub : Submodule.Quotient.mk (∑ i : Fin k, c' (Sum.inl i) • genΨ i) = (0 : M0 S) := by
          simp only [c', Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
          rw [Submodule.Quotient.mk_sub]
          exact sub_eq_zero.mpr h1.symm
        exact (Submodule.Quotient.mk_eq_zero (deltaChiMulDeltaPsi S)).mp hsub
      have hliftD : ∀ y ∈ deltaChiMulDeltaPsi S, ∃ t ∈ Submodule.span S.𝕋 E,
          (∀ v : Fin s, t (Sum.inr v) = 0) ∧
          (∑ i : Fin k, t (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i)) = y.1 := by
        intro y hy
        refine Submodule.span_induction
          (p := fun y _ ↦ ∃ t ∈ Submodule.span S.𝕋 E,
            (∀ v : Fin s, t (Sum.inr v) = 0) ∧
            (∑ i : Fin k, t (Sum.inl i) • ribetDeltaGen S.ρ S.ψ (g₀ i)) = y.1)
          (fun x hx ↦ ?_)
          ⟨0, Submodule.zero_mem _, fun _ ↦ rfl, by simp⟩
          (fun x y _ _ ⟨t₁, ht₁, h1z, h1⟩ ⟨t₂, ht₂, h2z, h2⟩ ↦
            ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, fun v ↦ by simp [h1z v, h2z v], by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, h1, h2]; rfl⟩)
          (fun r x _ ⟨t, ht, htz, h1⟩ ↦
            ⟨r • t, Submodule.smul_mem _ r ht, fun v ↦ by simp [htz v], by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, h1]; rfl⟩) hy
        rcases hx with ⟨g, h, hgh⟩
        have hgχ : ribetDeltaGen S.ρ S.χ g ∈
            Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.χ (g₀ i)) := by
          rw [hspanΧ]; exact Submodule.subset_span ⟨g, rfl⟩
        have hhψ : ribetDeltaGen S.ρ S.ψ h ∈
            Submodule.span S.𝕋 (Set.range fun j ↦ ribetDeltaGen S.ρ S.ψ (g₀ j)) := by
          rw [hspanΨ]; exact Submodule.subset_span ⟨h, rfl⟩
        obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hgχ
        obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hhψ
        have hpair : ∀ i j : Fin k, ∃ δ : Fin k → S.𝕋,
            (ribetDeltaGen S.ρ S.ψ (g₀ i) +
              (((S.ψ (g₀ i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g₀ i) : S.𝕋ˣ) : S.𝕋)) •
                (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) *
              ribetDeltaGen S.ρ S.ψ (g₀ j) =
            ∑ l : Fin k, δ l • ribetDeltaGen S.ρ S.ψ (g₀ l) := fun i j ↦ by
          have hshift : ribetDeltaGen S.ρ S.ψ (g₀ i) +
              (((S.ψ (g₀ i) : S.𝕋ˣ) : S.𝕋) - ((S.χ (g₀ i) : S.𝕋ˣ) : S.𝕋)) •
                (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) =
              ribetDeltaGen S.ρ S.χ (g₀ i) := by
            simp only [ribetDeltaGen, sub_smul]; abel
          rw [hshift]
          have hmem : ribetDeltaGen S.ρ S.χ (g₀ i) * ribetDeltaGen S.ρ S.ψ (g₀ j) ∈
              Submodule.span S.𝕋 (Set.range fun l ↦ ribetDeltaGen S.ρ S.ψ (g₀ l)) := by
            rw [hspanΨ]; exact mul_deltaChi_deltaPsi_mem S (g₀ i) (g₀ j)
          obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
          exact ⟨fun l ↦ d l, by simpa [Finsupp.sum_fintype] using hd.symm⟩
        choose δ hδ using hpair
        let tPair : Fin k → Fin k → (Fin k ⊕ Fin s → S.𝕋) := fun i j ↦
          fun | Sum.inl l => δ i j l | Sum.inr _ => 0
        have htPair_mem : ∀ i j, tPair i j ∈ E := fun i j ↦
          Or.inl (Or.inl (Or.inr ⟨fun _ ↦ rfl, i, j, hδ i j⟩))
        let t : Fin k ⊕ Fin s → S.𝕋 := ∑ i : Fin k, ∑ j : Fin k, (a i * b j) • tPair i j
        refine ⟨t, Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (htPair_mem i j)),
          fun v ↦ by simp [t, tPair], ?_⟩
        rw [hgh, ← ha, ← hb, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
          Finset.sum_mul]
        simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        have hstep : ∀ i j : Fin k,
            ribetDeltaGen S.ρ S.χ (g₀ i) * ribetDeltaGen S.ρ S.ψ (g₀ j) =
              ∑ l : Fin k, δ i j l • ribetDeltaGen S.ρ S.ψ (g₀ l) := fun i j ↦ by
          rw [← hδ i j]; congr 1; simp only [ribetDeltaGen, sub_smul]; abel
        simp_rw [hstep, Finset.smul_sum, smul_smul]
        simp only [t, tPair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
      obtain ⟨t, ht_span, ht_inr, ht_eq⟩ := hliftD _ hc'_mem
      let c'' := c' - t
      have hc''_mem : c'' ∈ E := Or.inl (Or.inl (Or.inl ⟨fun v ↦ by
        simp [c'', hc'_inr v, ht_inr v], by
        simp only [c'', Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ht_eq]
        exact sub_eq_zero.mpr (by simp [genΨ])⟩))
      have hdecomp : c = q + t + c'' := by simp [c'', c']
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.add_mem _ hq_span ht_span) (Submodule.subset_span hc''_mem)
    · rw [Submodule.span_le]
      intro c hc
      change c ∈ LinearMap.ker π
      rw [LinearMap.mem_ker, hπ_eq]
      rcases hc with ((⟨hz, hsum⟩ | ⟨hz, i, j, hsum⟩) | ⟨hz, σ, hσ, hsum⟩) | ⟨v, σ, hσ, hz, hsum⟩
      · have hzero : ∑ l : Fin k, c (Sum.inl l) • genΨ l = 0 := by ext1; simpa [genΨ] using hsum
        have hy : (fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) = 0 :=
          funext fun w ↦ hz _
        rw [hzero, hy]; exact (relSubmoduleQ S).mkQ.map_zero
      · have hmemD : ∑ l : Fin k, c (Sum.inl l) • genΨ l ∈ deltaChiMulDeltaPsi S := by
          refine Submodule.subset_span ⟨g₀ i, g₀ j, ?_⟩
          simp only [Submodule.coe_sum, SetLike.val_smul, genΨ]
          rw [← hsum]; congr 1; simp only [ribetDeltaGen, sub_smul]; abel
        have hy : (fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) = 0 :=
          funext fun w ↦ hz _
        rw [hy, (Submodule.Quotient.mk_eq_zero (deltaChiMulDeltaPsi S)).mpr hmemD]
        exact (relSubmoduleQ S).mkQ.map_zero
      · have hsub : ∑ l : Fin k, c (Sum.inl l) • genΨ l =
            ⟨ribetDeltaGen S.ρ S.ψ σ, Submodule.subset_span ⟨σ, rfl⟩⟩ := by
          ext1; simpa [genΨ] using hsum
        have hy : (fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) = 0 :=
          funext fun w ↦ hz _
        rw [hsub, hy]
        have hq : (kappa0 S σ, (0 : OtherPlace S → S.𝕋)) ∈ relSubmoduleQ S :=
          Submodule.subset_span (Or.inl ⟨σ, hσ, rfl⟩)
        have hq' := Submodule.smul_mem (relSubmoduleQ S) ((S.ψ σ : S.𝕋ˣ) : S.𝕋) hq
        have heq : ((S.ψ σ : S.𝕋ˣ) : S.𝕋) • (kappa0 S σ, (0 : OtherPlace S → S.𝕋)) =
            (Submodule.Quotient.mk ⟨ribetDeltaGen S.ρ S.ψ σ, Submodule.subset_span ⟨σ, rfl⟩⟩, 0) := by
          ext1
          · simp only [Prod.smul_fst, kappa0, smul_smul]
            have h1 : ((S.ψ σ : S.𝕋ˣ) : S.𝕋) * (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) = 1 := by
              exact_mod_cast (S.ψ σ).mul_inv
            rw [h1, one_smul]
          · simp
        rw [heq] at hq'
        exact (Submodule.Quotient.mk_eq_zero (relSubmoduleQ S)).mpr hq'
      · have hsub : ∑ l : Fin k, c (Sum.inl l) • genΨ l =
            ⟨ribetDeltaGen S.ρ S.ψ σ, Submodule.subset_span ⟨σ, rfl⟩⟩ := by
          ext1; simpa [genΨ] using hsum
        rw [hsub]
        have hq : (kappa0 S σ, -Pi.single (M := fun _ : OtherPlace S ↦ S.𝕋) (placeEquiv v)
            ((((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1))) ∈ relSubmoduleQ S :=
          Submodule.subset_span (Or.inr ⟨placeEquiv v, σ, hσ, rfl⟩)
        have hq' := Submodule.smul_mem (relSubmoduleQ S) ((S.ψ σ : S.𝕋ˣ) : S.𝕋) hq
        have heq : ((S.ψ σ : S.𝕋ˣ) : S.𝕋) •
            (kappa0 S σ, -Pi.single (M := fun _ : OtherPlace S ↦ S.𝕋) (placeEquiv v)
              ((((S.χ σ * (S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) - 1))) =
            (Submodule.Quotient.mk ⟨ribetDeltaGen S.ρ S.ψ σ, Submodule.subset_span ⟨σ, rfl⟩⟩,
              fun w : OtherPlace S ↦ c (Sum.inr (placeEquiv.symm w))) := by
          ext1
          · simp only [Prod.smul_fst, kappa0, smul_smul]
            have h1 : ((S.ψ σ : S.𝕋ˣ) : S.𝕋) * (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) = 1 := by
              exact_mod_cast (S.ψ σ).mul_inv
            rw [h1, one_smul]
          · ext w
            simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul,
              hz (placeEquiv.symm w), Equiv.symm_apply_eq]
            by_cases hw : w = placeEquiv v
            · subst hw
              simp only [↓reduceIte, Units.val_mul, mul_neg, mul_sub, mul_one]
              have h1 : ((S.ψ σ : S.𝕋ˣ) : S.𝕋) * (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋) = 1 := by
                exact_mod_cast (S.ψ σ).mul_inv
              rw [show ((S.ψ σ : S.𝕋ˣ) : S.𝕋) *
                  (((S.χ σ : S.𝕋ˣ) : S.𝕋) * (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋)) =
                ((S.χ σ : S.𝕋ˣ) : S.𝕋) *
                  (((S.ψ σ : S.𝕋ˣ) : S.𝕋) * (((S.ψ σ)⁻¹ : S.𝕋ˣ) : S.𝕋)) by ring, h1, mul_one]
              ring
            · simp [hw]
        rw [heq] at hq'
        exact (Submodule.Quotient.mk_eq_zero (relSubmoduleQ S)).mpr hq'
  exact mem_I_of_surj_span_det S.I π hπ_surj E hker hM

end ElementaryRelations

end Lib.BrumerStark.DyadicRibet.RelationMatrixHelper
