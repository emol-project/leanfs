import LeanFS.So210Data

/-! # Facts for `(210)`: the generation from the top and the Casimir at the top (stage 248)

By `decide +kernel`, one theorem per basis vector (a fact for many vectors at once uses too much memory), recombined by `fin_cases`. -/

namespace G2Phi

theorem G_1 : ∀ a b c : Fin 7, b < c →
    gdd 1 * wZ 1 a b c = ∑ m, gcf 1 m * actZ (sF (ggen 1 m)) (wZ (gix 1 m)) a b c := by decide +kernel

theorem G_2 : ∀ a b c : Fin 7, b < c →
    gdd 2 * wZ 2 a b c = ∑ m, gcf 2 m * actZ (sF (ggen 2 m)) (wZ (gix 2 m)) a b c := by decide +kernel

theorem G_3 : ∀ a b c : Fin 7, b < c →
    gdd 3 * wZ 3 a b c = ∑ m, gcf 3 m * actZ (sF (ggen 3 m)) (wZ (gix 3 m)) a b c := by decide +kernel

theorem G_4 : ∀ a b c : Fin 7, b < c →
    gdd 4 * wZ 4 a b c = ∑ m, gcf 4 m * actZ (sF (ggen 4 m)) (wZ (gix 4 m)) a b c := by decide +kernel

theorem G_5 : ∀ a b c : Fin 7, b < c →
    gdd 5 * wZ 5 a b c = ∑ m, gcf 5 m * actZ (sF (ggen 5 m)) (wZ (gix 5 m)) a b c := by decide +kernel

theorem G_6 : ∀ a b c : Fin 7, b < c →
    gdd 6 * wZ 6 a b c = ∑ m, gcf 6 m * actZ (sF (ggen 6 m)) (wZ (gix 6 m)) a b c := by decide +kernel

theorem G_7 : ∀ a b c : Fin 7, b < c →
    gdd 7 * wZ 7 a b c = ∑ m, gcf 7 m * actZ (sF (ggen 7 m)) (wZ (gix 7 m)) a b c := by decide +kernel

theorem G_8 : ∀ a b c : Fin 7, b < c →
    gdd 8 * wZ 8 a b c = ∑ m, gcf 8 m * actZ (sF (ggen 8 m)) (wZ (gix 8 m)) a b c := by decide +kernel

theorem G_9 : ∀ a b c : Fin 7, b < c →
    gdd 9 * wZ 9 a b c = ∑ m, gcf 9 m * actZ (sF (ggen 9 m)) (wZ (gix 9 m)) a b c := by decide +kernel

theorem G_10 : ∀ a b c : Fin 7, b < c →
    gdd 10 * wZ 10 a b c = ∑ m, gcf 10 m * actZ (sF (ggen 10 m)) (wZ (gix 10 m)) a b c := by decide +kernel

theorem G_11 : ∀ a b c : Fin 7, b < c →
    gdd 11 * wZ 11 a b c = ∑ m, gcf 11 m * actZ (sF (ggen 11 m)) (wZ (gix 11 m)) a b c := by decide +kernel

theorem G_12 : ∀ a b c : Fin 7, b < c →
    gdd 12 * wZ 12 a b c = ∑ m, gcf 12 m * actZ (sF (ggen 12 m)) (wZ (gix 12 m)) a b c := by decide +kernel

theorem G_13 : ∀ a b c : Fin 7, b < c →
    gdd 13 * wZ 13 a b c = ∑ m, gcf 13 m * actZ (sF (ggen 13 m)) (wZ (gix 13 m)) a b c := by decide +kernel

theorem G_14 : ∀ a b c : Fin 7, b < c →
    gdd 14 * wZ 14 a b c = ∑ m, gcf 14 m * actZ (sF (ggen 14 m)) (wZ (gix 14 m)) a b c := by decide +kernel

theorem G_15 : ∀ a b c : Fin 7, b < c →
    gdd 15 * wZ 15 a b c = ∑ m, gcf 15 m * actZ (sF (ggen 15 m)) (wZ (gix 15 m)) a b c := by decide +kernel

theorem G_16 : ∀ a b c : Fin 7, b < c →
    gdd 16 * wZ 16 a b c = ∑ m, gcf 16 m * actZ (sF (ggen 16 m)) (wZ (gix 16 m)) a b c := by decide +kernel

theorem G_17 : ∀ a b c : Fin 7, b < c →
    gdd 17 * wZ 17 a b c = ∑ m, gcf 17 m * actZ (sF (ggen 17 m)) (wZ (gix 17 m)) a b c := by decide +kernel

theorem G_18 : ∀ a b c : Fin 7, b < c →
    gdd 18 * wZ 18 a b c = ∑ m, gcf 18 m * actZ (sF (ggen 18 m)) (wZ (gix 18 m)) a b c := by decide +kernel

theorem G_19 : ∀ a b c : Fin 7, b < c →
    gdd 19 * wZ 19 a b c = ∑ m, gcf 19 m * actZ (sF (ggen 19 m)) (wZ (gix 19 m)) a b c := by decide +kernel

theorem G_20 : ∀ a b c : Fin 7, b < c →
    gdd 20 * wZ 20 a b c = ∑ m, gcf 20 m * actZ (sF (ggen 20 m)) (wZ (gix 20 m)) a b c := by decide +kernel

theorem G_21 : ∀ a b c : Fin 7, b < c →
    gdd 21 * wZ 21 a b c = ∑ m, gcf 21 m * actZ (sF (ggen 21 m)) (wZ (gix 21 m)) a b c := by decide +kernel

theorem G_22 : ∀ a b c : Fin 7, b < c →
    gdd 22 * wZ 22 a b c = ∑ m, gcf 22 m * actZ (sF (ggen 22 m)) (wZ (gix 22 m)) a b c := by decide +kernel

theorem G_23 : ∀ a b c : Fin 7, b < c →
    gdd 23 * wZ 23 a b c = ∑ m, gcf 23 m * actZ (sF (ggen 23 m)) (wZ (gix 23 m)) a b c := by decide +kernel

theorem G_24 : ∀ a b c : Fin 7, b < c →
    gdd 24 * wZ 24 a b c = ∑ m, gcf 24 m * actZ (sF (ggen 24 m)) (wZ (gix 24 m)) a b c := by decide +kernel

theorem G_25 : ∀ a b c : Fin 7, b < c →
    gdd 25 * wZ 25 a b c = ∑ m, gcf 25 m * actZ (sF (ggen 25 m)) (wZ (gix 25 m)) a b c := by decide +kernel

theorem G_26 : ∀ a b c : Fin 7, b < c →
    gdd 26 * wZ 26 a b c = ∑ m, gcf 26 m * actZ (sF (ggen 26 m)) (wZ (gix 26 m)) a b c := by decide +kernel

theorem G_27 : ∀ a b c : Fin 7, b < c →
    gdd 27 * wZ 27 a b c = ∑ m, gcf 27 m * actZ (sF (ggen 27 m)) (wZ (gix 27 m)) a b c := by decide +kernel

theorem G_28 : ∀ a b c : Fin 7, b < c →
    gdd 28 * wZ 28 a b c = ∑ m, gcf 28 m * actZ (sF (ggen 28 m)) (wZ (gix 28 m)) a b c := by decide +kernel

theorem G_29 : ∀ a b c : Fin 7, b < c →
    gdd 29 * wZ 29 a b c = ∑ m, gcf 29 m * actZ (sF (ggen 29 m)) (wZ (gix 29 m)) a b c := by decide +kernel

theorem G_30 : ∀ a b c : Fin 7, b < c →
    gdd 30 * wZ 30 a b c = ∑ m, gcf 30 m * actZ (sF (ggen 30 m)) (wZ (gix 30 m)) a b c := by decide +kernel

theorem G_31 : ∀ a b c : Fin 7, b < c →
    gdd 31 * wZ 31 a b c = ∑ m, gcf 31 m * actZ (sF (ggen 31 m)) (wZ (gix 31 m)) a b c := by decide +kernel

theorem G_32 : ∀ a b c : Fin 7, b < c →
    gdd 32 * wZ 32 a b c = ∑ m, gcf 32 m * actZ (sF (ggen 32 m)) (wZ (gix 32 m)) a b c := by decide +kernel

theorem G_33 : ∀ a b c : Fin 7, b < c →
    gdd 33 * wZ 33 a b c = ∑ m, gcf 33 m * actZ (sF (ggen 33 m)) (wZ (gix 33 m)) a b c := by decide +kernel

theorem G_34 : ∀ a b c : Fin 7, b < c →
    gdd 34 * wZ 34 a b c = ∑ m, gcf 34 m * actZ (sF (ggen 34 m)) (wZ (gix 34 m)) a b c := by decide +kernel

theorem G_35 : ∀ a b c : Fin 7, b < c →
    gdd 35 * wZ 35 a b c = ∑ m, gcf 35 m * actZ (sF (ggen 35 m)) (wZ (gix 35 m)) a b c := by decide +kernel

theorem G_36 : ∀ a b c : Fin 7, b < c →
    gdd 36 * wZ 36 a b c = ∑ m, gcf 36 m * actZ (sF (ggen 36 m)) (wZ (gix 36 m)) a b c := by decide +kernel

theorem G_37 : ∀ a b c : Fin 7, b < c →
    gdd 37 * wZ 37 a b c = ∑ m, gcf 37 m * actZ (sF (ggen 37 m)) (wZ (gix 37 m)) a b c := by decide +kernel

theorem G_38 : ∀ a b c : Fin 7, b < c →
    gdd 38 * wZ 38 a b c = ∑ m, gcf 38 m * actZ (sF (ggen 38 m)) (wZ (gix 38 m)) a b c := by decide +kernel

theorem G_39 : ∀ a b c : Fin 7, b < c →
    gdd 39 * wZ 39 a b c = ∑ m, gcf 39 m * actZ (sF (ggen 39 m)) (wZ (gix 39 m)) a b c := by decide +kernel

theorem G_40 : ∀ a b c : Fin 7, b < c →
    gdd 40 * wZ 40 a b c = ∑ m, gcf 40 m * actZ (sF (ggen 40 m)) (wZ (gix 40 m)) a b c := by decide +kernel

theorem G_41 : ∀ a b c : Fin 7, b < c →
    gdd 41 * wZ 41 a b c = ∑ m, gcf 41 m * actZ (sF (ggen 41 m)) (wZ (gix 41 m)) a b c := by decide +kernel

theorem G_42 : ∀ a b c : Fin 7, b < c →
    gdd 42 * wZ 42 a b c = ∑ m, gcf 42 m * actZ (sF (ggen 42 m)) (wZ (gix 42 m)) a b c := by decide +kernel

theorem G_43 : ∀ a b c : Fin 7, b < c →
    gdd 43 * wZ 43 a b c = ∑ m, gcf 43 m * actZ (sF (ggen 43 m)) (wZ (gix 43 m)) a b c := by decide +kernel

theorem G_44 : ∀ a b c : Fin 7, b < c →
    gdd 44 * wZ 44 a b c = ∑ m, gcf 44 m * actZ (sF (ggen 44 m)) (wZ (gix 44 m)) a b c := by decide +kernel

theorem G_45 : ∀ a b c : Fin 7, b < c →
    gdd 45 * wZ 45 a b c = ∑ m, gcf 45 m * actZ (sF (ggen 45 m)) (wZ (gix 45 m)) a b c := by decide +kernel

theorem G_46 : ∀ a b c : Fin 7, b < c →
    gdd 46 * wZ 46 a b c = ∑ m, gcf 46 m * actZ (sF (ggen 46 m)) (wZ (gix 46 m)) a b c := by decide +kernel

theorem G_47 : ∀ a b c : Fin 7, b < c →
    gdd 47 * wZ 47 a b c = ∑ m, gcf 47 m * actZ (sF (ggen 47 m)) (wZ (gix 47 m)) a b c := by decide +kernel

theorem G_48 : ∀ a b c : Fin 7, b < c →
    gdd 48 * wZ 48 a b c = ∑ m, gcf 48 m * actZ (sF (ggen 48 m)) (wZ (gix 48 m)) a b c := by decide +kernel

theorem G_49 : ∀ a b c : Fin 7, b < c →
    gdd 49 * wZ 49 a b c = ∑ m, gcf 49 m * actZ (sF (ggen 49 m)) (wZ (gix 49 m)) a b c := by decide +kernel

theorem G_50 : ∀ a b c : Fin 7, b < c →
    gdd 50 * wZ 50 a b c = ∑ m, gcf 50 m * actZ (sF (ggen 50 m)) (wZ (gix 50 m)) a b c := by decide +kernel

theorem G_51 : ∀ a b c : Fin 7, b < c →
    gdd 51 * wZ 51 a b c = ∑ m, gcf 51 m * actZ (sF (ggen 51 m)) (wZ (gix 51 m)) a b c := by decide +kernel

theorem G_52 : ∀ a b c : Fin 7, b < c →
    gdd 52 * wZ 52 a b c = ∑ m, gcf 52 m * actZ (sF (ggen 52 m)) (wZ (gix 52 m)) a b c := by decide +kernel

theorem G_53 : ∀ a b c : Fin 7, b < c →
    gdd 53 * wZ 53 a b c = ∑ m, gcf 53 m * actZ (sF (ggen 53 m)) (wZ (gix 53 m)) a b c := by decide +kernel

theorem G_54 : ∀ a b c : Fin 7, b < c →
    gdd 54 * wZ 54 a b c = ∑ m, gcf 54 m * actZ (sF (ggen 54 m)) (wZ (gix 54 m)) a b c := by decide +kernel

theorem G_55 : ∀ a b c : Fin 7, b < c →
    gdd 55 * wZ 55 a b c = ∑ m, gcf 55 m * actZ (sF (ggen 55 m)) (wZ (gix 55 m)) a b c := by decide +kernel

theorem G_56 : ∀ a b c : Fin 7, b < c →
    gdd 56 * wZ 56 a b c = ∑ m, gcf 56 m * actZ (sF (ggen 56 m)) (wZ (gix 56 m)) a b c := by decide +kernel

theorem G_57 : ∀ a b c : Fin 7, b < c →
    gdd 57 * wZ 57 a b c = ∑ m, gcf 57 m * actZ (sF (ggen 57 m)) (wZ (gix 57 m)) a b c := by decide +kernel

theorem G_58 : ∀ a b c : Fin 7, b < c →
    gdd 58 * wZ 58 a b c = ∑ m, gcf 58 m * actZ (sF (ggen 58 m)) (wZ (gix 58 m)) a b c := by decide +kernel

theorem G_59 : ∀ a b c : Fin 7, b < c →
    gdd 59 * wZ 59 a b c = ∑ m, gcf 59 m * actZ (sF (ggen 59 m)) (wZ (gix 59 m)) a b c := by decide +kernel

theorem G_60 : ∀ a b c : Fin 7, b < c →
    gdd 60 * wZ 60 a b c = ∑ m, gcf 60 m * actZ (sF (ggen 60 m)) (wZ (gix 60 m)) a b c := by decide +kernel

theorem G_61 : ∀ a b c : Fin 7, b < c →
    gdd 61 * wZ 61 a b c = ∑ m, gcf 61 m * actZ (sF (ggen 61 m)) (wZ (gix 61 m)) a b c := by decide +kernel

theorem G_62 : ∀ a b c : Fin 7, b < c →
    gdd 62 * wZ 62 a b c = ∑ m, gcf 62 m * actZ (sF (ggen 62 m)) (wZ (gix 62 m)) a b c := by decide +kernel

theorem G_63 : ∀ a b c : Fin 7, b < c →
    gdd 63 * wZ 63 a b c = ∑ m, gcf 63 m * actZ (sF (ggen 63 m)) (wZ (gix 63 m)) a b c := by decide +kernel

theorem G_64 : ∀ a b c : Fin 7, b < c →
    gdd 64 * wZ 64 a b c = ∑ m, gcf 64 m * actZ (sF (ggen 64 m)) (wZ (gix 64 m)) a b c := by decide +kernel

theorem G_65 : ∀ a b c : Fin 7, b < c →
    gdd 65 * wZ 65 a b c = ∑ m, gcf 65 m * actZ (sF (ggen 65 m)) (wZ (gix 65 m)) a b c := by decide +kernel

theorem G_66 : ∀ a b c : Fin 7, b < c →
    gdd 66 * wZ 66 a b c = ∑ m, gcf 66 m * actZ (sF (ggen 66 m)) (wZ (gix 66 m)) a b c := by decide +kernel

theorem G_67 : ∀ a b c : Fin 7, b < c →
    gdd 67 * wZ 67 a b c = ∑ m, gcf 67 m * actZ (sF (ggen 67 m)) (wZ (gix 67 m)) a b c := by decide +kernel

theorem G_68 : ∀ a b c : Fin 7, b < c →
    gdd 68 * wZ 68 a b c = ∑ m, gcf 68 m * actZ (sF (ggen 68 m)) (wZ (gix 68 m)) a b c := by decide +kernel

theorem G_69 : ∀ a b c : Fin 7, b < c →
    gdd 69 * wZ 69 a b c = ∑ m, gcf 69 m * actZ (sF (ggen 69 m)) (wZ (gix 69 m)) a b c := by decide +kernel

theorem G_70 : ∀ a b c : Fin 7, b < c →
    gdd 70 * wZ 70 a b c = ∑ m, gcf 70 m * actZ (sF (ggen 70 m)) (wZ (gix 70 m)) a b c := by decide +kernel

theorem G_71 : ∀ a b c : Fin 7, b < c →
    gdd 71 * wZ 71 a b c = ∑ m, gcf 71 m * actZ (sF (ggen 71 m)) (wZ (gix 71 m)) a b c := by decide +kernel

theorem G_72 : ∀ a b c : Fin 7, b < c →
    gdd 72 * wZ 72 a b c = ∑ m, gcf 72 m * actZ (sF (ggen 72 m)) (wZ (gix 72 m)) a b c := by decide +kernel

theorem G_73 : ∀ a b c : Fin 7, b < c →
    gdd 73 * wZ 73 a b c = ∑ m, gcf 73 m * actZ (sF (ggen 73 m)) (wZ (gix 73 m)) a b c := by decide +kernel

theorem G_74 : ∀ a b c : Fin 7, b < c →
    gdd 74 * wZ 74 a b c = ∑ m, gcf 74 m * actZ (sF (ggen 74 m)) (wZ (gix 74 m)) a b c := by decide +kernel

theorem G_75 : ∀ a b c : Fin 7, b < c →
    gdd 75 * wZ 75 a b c = ∑ m, gcf 75 m * actZ (sF (ggen 75 m)) (wZ (gix 75 m)) a b c := by decide +kernel

theorem G_76 : ∀ a b c : Fin 7, b < c →
    gdd 76 * wZ 76 a b c = ∑ m, gcf 76 m * actZ (sF (ggen 76 m)) (wZ (gix 76 m)) a b c := by decide +kernel

theorem G_77 : ∀ a b c : Fin 7, b < c →
    gdd 77 * wZ 77 a b c = ∑ m, gcf 77 m * actZ (sF (ggen 77 m)) (wZ (gix 77 m)) a b c := by decide +kernel

theorem G_78 : ∀ a b c : Fin 7, b < c →
    gdd 78 * wZ 78 a b c = ∑ m, gcf 78 m * actZ (sF (ggen 78 m)) (wZ (gix 78 m)) a b c := by decide +kernel

theorem G_79 : ∀ a b c : Fin 7, b < c →
    gdd 79 * wZ 79 a b c = ∑ m, gcf 79 m * actZ (sF (ggen 79 m)) (wZ (gix 79 m)) a b c := by decide +kernel

theorem G_80 : ∀ a b c : Fin 7, b < c →
    gdd 80 * wZ 80 a b c = ∑ m, gcf 80 m * actZ (sF (ggen 80 m)) (wZ (gix 80 m)) a b c := by decide +kernel

theorem G_81 : ∀ a b c : Fin 7, b < c →
    gdd 81 * wZ 81 a b c = ∑ m, gcf 81 m * actZ (sF (ggen 81 m)) (wZ (gix 81 m)) a b c := by decide +kernel

theorem G_82 : ∀ a b c : Fin 7, b < c →
    gdd 82 * wZ 82 a b c = ∑ m, gcf 82 m * actZ (sF (ggen 82 m)) (wZ (gix 82 m)) a b c := by decide +kernel

theorem G_83 : ∀ a b c : Fin 7, b < c →
    gdd 83 * wZ 83 a b c = ∑ m, gcf 83 m * actZ (sF (ggen 83 m)) (wZ (gix 83 m)) a b c := by decide +kernel

theorem G_84 : ∀ a b c : Fin 7, b < c →
    gdd 84 * wZ 84 a b c = ∑ m, gcf 84 m * actZ (sF (ggen 84 m)) (wZ (gix 84 m)) a b c := by decide +kernel

theorem G_85 : ∀ a b c : Fin 7, b < c →
    gdd 85 * wZ 85 a b c = ∑ m, gcf 85 m * actZ (sF (ggen 85 m)) (wZ (gix 85 m)) a b c := by decide +kernel

theorem G_86 : ∀ a b c : Fin 7, b < c →
    gdd 86 * wZ 86 a b c = ∑ m, gcf 86 m * actZ (sF (ggen 86 m)) (wZ (gix 86 m)) a b c := by decide +kernel

theorem G_87 : ∀ a b c : Fin 7, b < c →
    gdd 87 * wZ 87 a b c = ∑ m, gcf 87 m * actZ (sF (ggen 87 m)) (wZ (gix 87 m)) a b c := by decide +kernel

theorem G_88 : ∀ a b c : Fin 7, b < c →
    gdd 88 * wZ 88 a b c = ∑ m, gcf 88 m * actZ (sF (ggen 88 m)) (wZ (gix 88 m)) a b c := by decide +kernel

theorem G_89 : ∀ a b c : Fin 7, b < c →
    gdd 89 * wZ 89 a b c = ∑ m, gcf 89 m * actZ (sF (ggen 89 m)) (wZ (gix 89 m)) a b c := by decide +kernel

theorem G_90 : ∀ a b c : Fin 7, b < c →
    gdd 90 * wZ 90 a b c = ∑ m, gcf 90 m * actZ (sF (ggen 90 m)) (wZ (gix 90 m)) a b c := by decide +kernel

theorem G_91 : ∀ a b c : Fin 7, b < c →
    gdd 91 * wZ 91 a b c = ∑ m, gcf 91 m * actZ (sF (ggen 91 m)) (wZ (gix 91 m)) a b c := by decide +kernel

theorem G_92 : ∀ a b c : Fin 7, b < c →
    gdd 92 * wZ 92 a b c = ∑ m, gcf 92 m * actZ (sF (ggen 92 m)) (wZ (gix 92 m)) a b c := by decide +kernel

theorem G_93 : ∀ a b c : Fin 7, b < c →
    gdd 93 * wZ 93 a b c = ∑ m, gcf 93 m * actZ (sF (ggen 93 m)) (wZ (gix 93 m)) a b c := by decide +kernel

theorem G_94 : ∀ a b c : Fin 7, b < c →
    gdd 94 * wZ 94 a b c = ∑ m, gcf 94 m * actZ (sF (ggen 94 m)) (wZ (gix 94 m)) a b c := by decide +kernel

theorem G_95 : ∀ a b c : Fin 7, b < c →
    gdd 95 * wZ 95 a b c = ∑ m, gcf 95 m * actZ (sF (ggen 95 m)) (wZ (gix 95 m)) a b c := by decide +kernel

theorem G_96 : ∀ a b c : Fin 7, b < c →
    gdd 96 * wZ 96 a b c = ∑ m, gcf 96 m * actZ (sF (ggen 96 m)) (wZ (gix 96 m)) a b c := by decide +kernel

theorem G_97 : ∀ a b c : Fin 7, b < c →
    gdd 97 * wZ 97 a b c = ∑ m, gcf 97 m * actZ (sF (ggen 97 m)) (wZ (gix 97 m)) a b c := by decide +kernel

theorem G_98 : ∀ a b c : Fin 7, b < c →
    gdd 98 * wZ 98 a b c = ∑ m, gcf 98 m * actZ (sF (ggen 98 m)) (wZ (gix 98 m)) a b c := by decide +kernel

theorem G_99 : ∀ a b c : Fin 7, b < c →
    gdd 99 * wZ 99 a b c = ∑ m, gcf 99 m * actZ (sF (ggen 99 m)) (wZ (gix 99 m)) a b c := by decide +kernel

theorem G_100 : ∀ a b c : Fin 7, b < c →
    gdd 100 * wZ 100 a b c = ∑ m, gcf 100 m * actZ (sF (ggen 100 m)) (wZ (gix 100 m)) a b c := by decide +kernel

theorem G_101 : ∀ a b c : Fin 7, b < c →
    gdd 101 * wZ 101 a b c = ∑ m, gcf 101 m * actZ (sF (ggen 101 m)) (wZ (gix 101 m)) a b c := by decide +kernel

theorem G_102 : ∀ a b c : Fin 7, b < c →
    gdd 102 * wZ 102 a b c = ∑ m, gcf 102 m * actZ (sF (ggen 102 m)) (wZ (gix 102 m)) a b c := by decide +kernel

theorem G_103 : ∀ a b c : Fin 7, b < c →
    gdd 103 * wZ 103 a b c = ∑ m, gcf 103 m * actZ (sF (ggen 103 m)) (wZ (gix 103 m)) a b c := by decide +kernel

theorem G_104 : ∀ a b c : Fin 7, b < c →
    gdd 104 * wZ 104 a b c = ∑ m, gcf 104 m * actZ (sF (ggen 104 m)) (wZ (gix 104 m)) a b c := by decide +kernel

lemma G_int (k : Fin 105) (hk : k ≠ 0) : ∀ a b c : Fin 7, b < c →
    gdd k * wZ k a b c = ∑ m, gcf k m * actZ (sF (ggen k m)) (wZ (gix k m)) a b c := by
  fin_cases k
  · exact absurd rfl hk
  exacts [G_1, G_2, G_3, G_4, G_5, G_6, G_7, G_8, G_9, G_10, G_11, G_12, G_13, G_14, G_15, G_16, G_17, G_18, G_19, G_20, G_21, G_22, G_23, G_24, G_25, G_26, G_27, G_28, G_29, G_30, G_31, G_32, G_33, G_34, G_35, G_36, G_37, G_38, G_39, G_40, G_41, G_42, G_43, G_44, G_45, G_46, G_47, G_48, G_49, G_50, G_51, G_52, G_53, G_54, G_55, G_56, G_57, G_58, G_59, G_60, G_61, G_62, G_63, G_64, G_65, G_66, G_67, G_68, G_69, G_70, G_71, G_72, G_73, G_74, G_75, G_76, G_77, G_78, G_79, G_80, G_81, G_82, G_83, G_84, G_85, G_86, G_87, G_88, G_89, G_90, G_91, G_92, G_93, G_94, G_95, G_96, G_97, G_98, G_99, G_100, G_101, G_102, G_103, G_104]

theorem cas_top0 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 0 b c = 1512 * wZ 0 0 b c := by decide +kernel

theorem cas_top1 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 1 b c = 1512 * wZ 0 1 b c := by decide +kernel

theorem cas_top2 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 2 b c = 1512 * wZ 0 2 b c := by decide +kernel

theorem cas_top3 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 3 b c = 1512 * wZ 0 3 b c := by decide +kernel

theorem cas_top4 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 4 b c = 1512 * wZ 0 4 b c := by decide +kernel

theorem cas_top5 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 5 b c = 1512 * wZ 0 5 b c := by decide +kernel

theorem cas_top6 : ∀ b c : Fin 7,
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) 6 b c = 1512 * wZ 0 6 b c := by decide +kernel

lemma cas_top (a b c : Fin 7) :
    ∑ d, wc21 d * actZ (cX d) (actZ (cX (pc21 d)) (wZ 0)) a b c = 1512 * wZ 0 a b c := by
  fin_cases a
  exacts [cas_top0 b c, cas_top1 b c, cas_top2 b c, cas_top3 b c, cas_top4 b c, cas_top5 b c, cas_top6 b c]

end G2Phi
