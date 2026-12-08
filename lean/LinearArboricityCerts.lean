import LinearArboricity

namespace LinearArboricity.Certs

open LinearArboricity

-- 1. Cubic Class-1 & Class-2 Snarks (Delta = 3 -> la = 2)
def k4Edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def k4Forests : List (List Nat) := [[0,4,5],[1,2,3]]

theorem k4_lac_2_valid :
    isValidLinearForestPartition 4 k4Edges k4Forests = true ∧ k4Forests.length = 2 := by
  decide

def petersenEdges : List (Nat × Nat) :=
  [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),(7,9)]
def petersenForests : List (List Nat) := [[0,1,3,5,9,10,12],[2,4,6,7,8,11,13,14]]

theorem petersen_lac_2_valid :
    isValidLinearForestPartition 10 petersenEdges petersenForests = true ∧ petersenForests.length = 2 := by
  decide

def tietzeEdges : List (Nat × Nat) :=
  [(0,3),(0,6),(0,9),(1,4),(1,7),(1,10),(2,5),(2,8),(2,11),(3,4),(3,5),(4,5),(6,7),(6,11),(7,8),(8,9),(9,10),(10,11)]
def tietzeForests : List (List Nat) := [[0,1,3,4,6,7,9,13,16],[2,5,8,10,11,12,14,15,17]]

theorem tietze_lac_2_valid :
    isValidLinearForestPartition 12 tietzeEdges tietzeForests = true ∧ tietzeForests.length = 2 := by
  decide

def blanusaEdges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,10),(1,2),(1,6),(1,13),(2,3),(2,7),(3,4),(3,8),(4,9),(5,7),(5,8),(6,8),(6,9),
   (7,15),(9,16),(10,11),(10,14),(11,12),(11,15),(12,13),(12,16),(13,17),(14,16),(14,17),(15,17)]
def blanusaForests : List (List Nat) :=
  [[0,1,3,4,6,8,11,13,15,16,17,18,19,21,23,24,26],[2,5,7,9,10,12,14,20,22,25]]

theorem blanusa1_lac_2_valid :
    isValidLinearForestPartition 18 blanusaEdges blanusaForests = true ∧ blanusaForests.length = 2 := by
  decide

def flowerJ5Edges : List (Nat × Nat) :=
  [(0,5),(0,10),(0,15),(1,6),(1,11),(1,16),(2,7),(2,12),(2,17),(3,8),(3,13),(3,18),(4,9),(4,14),(4,19),
   (5,6),(5,9),(6,7),(7,8),(8,9),(10,11),(10,19),(11,12),(12,13),(13,14),(14,15),(15,16),(16,17),(17,18),(18,19)]
def flowerJ5Forests : List (List Nat) :=
  [[0,1,3,4,6,7,9,10,12,13,15,21,26,28],[2,5,8,11,14,16,17,18,19,20,22,23,24,25,27,29]]

theorem flower_j5_lac_2_valid :
    isValidLinearForestPartition 20 flowerJ5Edges flowerJ5Forests = true ∧ flowerJ5Forests.length = 2 := by
  decide

-- 2. 4-Regular (Delta = 4 -> la = 3): K5, K_{4,4}, Hypercube Q4
def k5Edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def k5Forests : List (List Nat) := [[0,1,6,7],[2,3,4,5],[8,9]]

theorem k5_lac_3_valid :
    isValidLinearForestPartition 5 k5Edges k5Forests = true ∧ k5Forests.length = 3 := by
  decide

def k44Edges : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7)]
def k44Forests : List (List Nat) := [[0,1,6,8,10],[2,3,7,9,12,13],[4,5,11,14,15]]

theorem k44_lac_3_valid :
    isValidLinearForestPartition 8 k44Edges k44Forests = true ∧ k44Forests.length = 3 := by
  decide

def q4Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(0,8),(1,3),(1,5),(1,9),(2,3),(2,6),(2,10),(3,7),(3,11),(4,5),(4,6),(4,12),(5,7),
   (5,13),(6,7),(6,14),(7,15),(8,9),(8,10),(8,12),(9,11),(9,13),(10,11),(10,14),(11,15),(12,13),(12,14),(13,15),(14,15)]
def q4Forests : List (List Nat) :=
  [[0,1,5,8,10,12,14,20,28],[2,3,6,9,11,16,18,19,22,24,26,27],[4,7,13,15,17,21,23,25,29,30,31]]

theorem q4_lac_3_valid :
    isValidLinearForestPartition 16 q4Edges q4Forests = true ∧ q4Forests.length = 3 := by
  decide

-- 3. 5-Regular (Delta = 5 -> la = 3) & R1.H2.R1.H2.R1.H1 Peeling Certs: K6, K_{5,5}, Clebsch (V=16)
def k6Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def k6Forests : List (List Nat) := [[0,1,6,11,12],[3,4,8,9,10],[2,5,7,13,14]]
def k6Peel : List Nat := [4,7,9,11,12]

theorem k6_lac_3_valid :
    isValidLinearForestPartition 6 k6Edges k6Forests = true ∧ k6Forests.length = 3 := by
  decide

theorem k6_r1_h2_peel_valid :
    isValidR1H2Peel 6 k6Edges k6Peel = true := by
  decide

def k55Edges : List (Nat × Nat) :=
  [(0,5),(0,6),(0,7),(0,8),(0,9),(1,5),(1,6),(1,7),(1,8),(1,9),(2,5),(2,6),(2,7),(2,8),(2,9),
   (3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9)]
def k55Forests : List (List Nat) := [[0,1,7,9,13,16,18,20],[3,4,8,10,14,15,17,21,22],[2,5,6,11,12,19,23,24]]
def k55Peel : List Nat := [0,1,7,8,11,14,15,17,23]

theorem k55_lac_3_valid :
    isValidLinearForestPartition 10 k55Edges k55Forests = true ∧ k55Forests.length = 3 := by
  decide

theorem k55_r1_h2_peel_valid :
    isValidR1H2Peel 10 k55Edges k55Peel = true := by
  decide

def clebschEdges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(0,8),(0,15),(1,3),(1,5),(1,9),(1,14),(2,3),(2,6),(2,10),(2,13),(3,7),(3,11),(3,12),
   (4,5),(4,6),(4,11),(4,12),(5,7),(5,10),(5,13),(6,7),(6,9),(6,14),(7,8),(7,15),(8,9),(8,10),(8,12),
   (9,11),(9,13),(10,11),(10,14),(11,15),(12,13),(12,14),(13,15),(14,15)]
def clebschForests : List (List Nat) :=
  [[0,1,8,10,14,15,18,21,22,24,26,27,28,36],
   [3,4,7,11,12,13,16,19,25,30,32,34,35],
   [2,5,6,9,17,20,23,29,31,33,37,38,39]]
def clebschPeel : List Nat := [0,1,6,9,13,16,17,24,26,30,32,34,35,37,38]

theorem clebsch_lac_3_valid :
    isValidLinearForestPartition 16 clebschEdges clebschForests = true ∧ clebschForests.length = 3 := by
  decide

theorem clebsch_r1_h2_peel_valid :
    isValidR1H2Peel 16 clebschEdges clebschPeel = true := by
  decide

-- 4. 6- & 7-Regular Complete Graphs (Delta = 6, 7 -> la = 4): K7, K8
def k7Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),
   (3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def k7Forests : List (List Nat) := [[0,1,8,13,15],[2,5,9,10,12,18],[3,4,6,14,16,17],[7,11,19,20]]

theorem k7_lac_4_valid :
    isValidLinearForestPartition 7 k7Edges k7Forests = true ∧ k7Forests.length = 4 := by
  decide

def k8Edges : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
def k8Forests : List (List Nat) :=
  [[0,2,11,17,19,22,24],[5,6,7,10,16,18,21],[3,12,13,15,20,23,26],[1,4,8,9,14,25,27]]

theorem k8_lac_4_valid :
    isValidLinearForestPartition 8 k8Edges k8Forests = true ∧ k8Forests.length = 4 := by
  decide

end LinearArboricity.Certs
