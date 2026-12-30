module

public import Batch01
public import Batch02
public import Batch03
public import Batch04
public import Batch05
public import Batch06
public import Batch07
public import Batch08
public import Batch09
public import Batch10
public import Batch11
public import Batch12

@[expose] public section
namespace MooreArithmetic

def additional : List ℕ :=
  degreesBatch01 ++
  degreesBatch02 ++
  degreesBatch03 ++
  degreesBatch04 ++
  degreesBatch05 ++
  degreesBatch06 ++
  degreesBatch07 ++
  degreesBatch08 ++
  degreesBatch09 ++
  degreesBatch10 ++
  degreesBatch11 ++
  degreesBatch12

theorem valid_additional : Verified additional :=
  validBatch01.append (validBatch02.append (validBatch03.append (validBatch04.append (validBatch05.append (validBatch06.append (validBatch07.append (validBatch08.append (validBatch09.append (validBatch10.append (validBatch11.append (validBatch12)))))))))))

end MooreArithmetic
