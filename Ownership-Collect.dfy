include "Ownership.dfy"
include "Bound.dfy"
include "Ownership-Flatten.dfy"
include "Set-Lemmata.dfy"

// 1. FlownerSpliut
// 2. Tertiary predicates ownerXX(o, pivot, owner)...
// 3. flowner functions, from a soup, via tertiary ownerXX predicates
// 4. nonflowner functions - collectStrictlyInside. collectOutsideAvoiding etc
///

// the stuff that does NOT depend on the Klon are doing the "horizontal" mapping
// between owner (bigger/deeper)  and  bound (smaller/shallower)
//
// actually, most of the code in this file is just about
// categorising owners of just one "soup"
// so the basis of that comparison, but not acutally doing it

// I think the ownerExceptPivot & friendsare wrongo.
// best attempt so far is at collectOutsi, soup0 side

///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////

//////////////////////////////////////////////    ,////////////////////////////////////////////////   ////////////////////////////////////// /;//

type FlownerSplit = f : preFlownerSplit | f.Valid() witness * //ARGH ARGH can't make a witness with a nonnill Object field in Dafny!

datatype preFlownerSplit = preFlownerSplit(
    soup : Owner,
    pivot : Object,
    fAll : Owner,
    fSin : Owner,
    fOut : Owner,
    fPvt : Owner
  ) {
    predicate Valid()
      {
      assume AllReady(flatten(soup));
      assume pivot.Ready();
    //  && AllReady(flatten(soup))   //should do b  etter than that…
    //  && pivot.Ready() //…ditto
//pivot in     && (pivot in fAll) // makes ready work... - but how much else does it kill?
         ///HMM. doesn't this ban certainly null casses?  better to do this with m.m.Keys?
     && (fAll == flatten(soup))
     && (fSin == collectStrictlyInside(soup,pivot))    //owner strictly inside
     && (fOut == collectOutsideAvoiding(soup,pivot)) //FOUT because it's fucked flownerStrictlyOutside(soup,pivot))
     && (fPvt == collectBeyondPivot(soup,pivot))   //FOUT     //same as collectBeyondPivot

     && fSin !! (fOut + fPvt)
    }

    lemma ExtraValid()
     requires Valid()
      ensures fAll == fSin + fOut + fPvt
    {
      assume AllReady(flatten(soup));
      assume pivot.Ready();
      HALIFAX(soup,pivot);
    }
  }

function {:timeLimit 20} flownerSplit(os : Owner,pivot : Object) : (rv : FlownerSplit)
  requires AllReady(flatten(os)) && pivot.Ready() ///PIVOTIN && (pivot in flatten(os))
  //  ensures flownerSplitOK(os, pivot, rv)
 {
  assert AllReady(flatten(os)) && pivot.Ready();
  assert AllReady(os);
  assert forall seed <- os :: seed.Ready();
  var fAll := flatten(os);
  var fSin := collectStrictlyInside(os,pivot);
  var fOut := collectOutsideAvoiding(os,pivot);
  var fPvt := collectBeyondPivot(os,pivot);
  var fs := preFlownerSplit(os,pivot,fAll,fSin,fOut,fPvt);
  assert fs.soup == os;
  assert fs.pivot == pivot;
  assert fs.Valid();
  fs.ExtraValid();
  assert flownerSplitOK(os, pivot, fs);
  fs
 }



predicate flownerSplitOK(soup : OWNR, pivot : Object, split : preFlownerSplit)
 // requires AllReady(soup) && pivot.Ready()
  {
      && (split.soup == soup)
      && (split.pivot == pivot)
      && (split.Valid())
  }


lemma UNPACK_flownerSplitOK(soup : OWNR, pivot : Object, split : FlownerSplit)
 //takes a soup & picot & split & vaisdates the split
  //shoudl valid call this?  or extravalid.
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires split.soup  == soup
  requires split.pivot == pivot

   ensures (split.fAll == flatten(soup))
   ensures (split.fSin == collectStrictlyInside(soup,pivot))
   ensures (split.fOut == collectOutsideAvoiding(soup,pivot))
   ensures (split.fPvt == collectBeyondPivot(soup,pivot))
   ensures (split.fAll == split.fSin + split.fOut + split.fPvt)
   ensures split.fSin !! (split.fOut + split.fPvt)

   ensures forall o <- (split.fOut) :: outside(o,pivot)
   ensures split.Valid()
{
  assert split.Valid();
  split.ExtraValid();
}

// // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // //
























///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// Tertiary Pivot predicates
////
////
//the "o" here - likelt in the whole file - should be changed to "seed" or at least "s"

predicate outsidePivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)   reads {}   { inside(seed, pivot) && inside(seed,owner) }
  //seed >= pivot is a selecwtion condition for this case
  //seed >= owner should be fucken built the fuck in

lemma LEMMA_outsidePivot(seed : Object, pivot : Object, owner : Object)
   requires inside(seed,owner)
    ensures outsidePivot(seed,pivot,owner) == inside(seed,pivot)
{}

predicate onlyPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)   reads {}   { inside(seed, pivot) && inside(seed,owner) &&  inside(pivot, owner) }
predicate exceptPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool) reads {}   { inside(seed, pivot) && inside(seed,owner) && outside(pivot, owner) }
   //should we explicitly require owner in seed.AMFO  aka seed inside owner?
   //well apart from the "preconditions to the preconditions" problem



  //  ensures ( ||  (     inside(seed,pivot)       && strictlyInside(owner,pivot))  //ownerStrictlyInside
  //            ||  (  onlyPivot(seed,pivot,owner) && pivotlyOutside(owner,pivot))  //owner
  //            ||  (exceptPivot(seed,pivot,owner) && pivotlyOutside(owner,pivot))  //insife from outside not  pivot
  //            ||  (    outside(seed,pivot)       && outside(owner,pivot)) )       //fully outside

predicate ownerStrictlyInside(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {strictlyInside(owner,pivot)}
predicate ownerInside(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {inside(owner,pivot)}
predicate ownerPivotlyOutside(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {pivotlyOutside(owner,pivot)}

predicate ownerStrictlyOutside(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {outside(owner,pivot) &&  outside(seed,pivot)}
predicate ownerOutside(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {outside(owner,pivot)}
predicate ownerOnlyPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {pivotlyOutside(owner,pivot) && onlyPivot(seed,pivot,owner)}
predicate ownerExceptPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {pivotlyOutside(owner,pivot) && exceptPivot(seed,pivot,owner)}
predicate ownerOutsidePivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {pivotlyOutside(owner,pivot) && outsidePivot(seed,owner,pivot)}

predicate ownerDisjunctPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)
    requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
        {ownerStrictlyOutside(seed,pivot,owner) || ownerExceptPivot(seed,pivot,owner)}
predicate ownerWithoutPivot(seed : Object, pivot : Object, owner : Object) : (rv : bool)
  requires seed.Ready() && pivot.Ready() && owner.Ready()  requires inside(seed, owner)  reads {}
    {outside(pivot,owner)}







///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// "Flowner" functions - functions that flatten a "soup" into a set  divided in some why with a pivot
////
////

function flownerAll(soup : Owner) : OWNR {assume forall s <- soup :: s.Ready(); (set seed <- soup, oo <- seed.AMFO :: oo)}
  //yes same as flatten() etc...

function flownerStrictlyInside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerStrictlyInside(seed,pivot,owner) :: owner}
function flownerStrictlyOutside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerStrictlyOutside(seed,pivot,owner) :: owner}

function flownerInside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerInside(seed,pivot,owner) :: owner}
function flownerOutside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerOutside(seed,pivot,owner) :: owner}

function flownerOnlyPivot(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerOnlyPivot(seed,pivot,owner) :: owner}
function flownerExceptPivot(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerExceptPivot(seed,pivot,owner) :: owner}
function flownerOutsidePivot(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerOutsidePivot(seed,pivot,owner) :: owner}

function flownerDisjunctPivot(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerDisjunctPivot(seed,pivot,owner) :: owner}


 function flownerEverythingOutside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 { flownerStrictlyOutside(soup,pivot) + flownerOutsidePivot(soup,pivot) }
 function flownerPivotlyOutside(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
   {set seed <- soup, owner <- seed.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerPivotlyOutside(seed,pivot,owner) :: owner}








///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// Non - "Flowner" flattening functions - functions that flatten a "soup" into a set  divided in some why with a pivot
//// alternatives, often recursive
////


     //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
    //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
  //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
 //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
//   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //

///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

predicate  ownerAvoidingAlt(seed : Object, pivot : Object, owner : Object) : (rv : bool)
 // given seed inside owner, is owner reachable NOT via the pivot
   decreases seed.AMFO, 2
    requires seed.Ready()
    requires owner.Ready()
//    requires inside(seed,owner)
     ensures (seed  == pivot) ==> not(rv)
     ensures (owner == pivot) ==> not(rv)
     ensures ((seed == owner) && (seed != pivot)) ==> rv
      {owner in collectObjectOwnerAvoiding(seed,pivot)}


predicate outsideAvoidingAlt(seed : Object, pivot : Object, owner : Object) : (rv : bool)
 // given seed inside owner, is seed outside pivot? AND is owner reachable NOT via the pivot
   decreases seed.AMFO, 2
    requires seed.Ready()
    requires owner.Ready()
//    requires inside(seed,owner)
     ensures outside(owner,pivot) <== rv
     ensures (seed  == pivot) ==> not(rv)
     ensures (owner == pivot) ==> not(rv)
     ensures (seed  == owner) ==> (outside(seed,pivot) <==> rv)
      {owner in collectObjectOutsideAvoiding(seed,pivot)}

predicate outsideAvoiding(seed : Object, pivot : Object, owner : Object) : (rv : bool)
 // given seed inside owner, is seed outside pivot? AND is owner reachable NOT via the pivot
   decreases seed.AMFO, 2
    requires seed.Ready()
    requires owner.Ready()
//    requires pivot.Ready()      ////KJX THEY FUCK YOU UP -  your preconditions
                                  ////THEY DON"T MEAN TO BUT THEY DO
     ensures outside(owner,pivot) <== rv
     ensures (seed  == pivot) ==> not(rv)
     ensures (owner == pivot) ==> not(rv)
     ensures (seed  == owner) ==> (outside(seed,pivot) <==> rv)
      { || (outside(seed,pivot) && inside(seed,owner))
        || (strictlyInside(seed,pivot) && (exists oo <- seed.owner :: (inside(oo,owner) && (outsideAvoiding(oo, pivot, owner)))))
      }

lemma ownerAvoidingAlt_RESULT(seed : Object, pivot : Object, owner : Object)
 // given seed inside owner, is seed outside pivot? AND is owner reachable NOT via the pivot
   decreases seed.AMFO, 2
    requires seed.Ready()
    requires owner.Ready()
    requires pivot.Ready()
//    requires inside(seed,owner)
    //  ensures ownerAvoidingAlt(seed,pivot,owner) <==  fromPartToWholeWithoutTheTroll(seed,owner,pivot)
    //  ensures ownerAvoidingAlt(seed,pivot,owner)  ==> fromPartToWholeWithoutTheTroll(seed,owner,pivot)
 ensures ownerAvoidingAlt(seed,pivot,owner)  <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot)
{
  var rv := ownerAvoidingAlt(seed,pivot,owner);
  if (seed == pivot) { assert not(rv); return; }
  if (owner == pivot) { assert not(rv); return; }

  assert seed  != pivot;
  assert owner != pivot;

  if not(inside(seed,owner)) {
      assert not(rv);
      assert not( fromPartToWholeWithoutTheTroll(seed,owner,pivot) );
      return;
      }


  if (seed == owner)
      {
        assert rv;
        assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);
        return;
      }

    // FUCKED_Inside_to_Strictly(seed,pivot);
    // assert inside(seed,pivot);

  if (outside(seed,pivot))  {
      assert inside(seed,owner);
      assert outside(seed, pivot);
      assert collectObjectOwnerAvoiding(seed,pivot) == seed.AMFO;
      assert owner in seed.AMFO;
      assert ownerAvoidingAlt(seed,pivot,owner);
      assert seed != pivot;
      assert seed != owner;
      assert inside(seed,owner);
ThereIsALightThatNeverGoesOut(seed,owner);
      assert (exists x <- seed.owner :: fromPartToWholeWithoutTheTroll(x,owner,pivot));
      assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);


    assert ownerAvoidingAlt(seed,pivot,owner)  <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);
     return;
  }

  if ((strictlyInside(seed,pivot) && (exists oo <- seed.owner :: (inside(oo,owner) && (ownerAvoidingAlt(oo,pivot,owner))))))
   {
     var oo :| (oo in seed.owner) && inside(oo,owner) && ownerAvoidingAlt(oo,pivot,owner);

    assert oo in seed.owner;
    assert inside(oo,owner);
    assert ownerAvoidingAlt(oo,pivot,owner);
    ownerAvoidingAlt_RESULT(oo,pivot,owner);
    assert ownerAvoidingAlt(oo,pivot,owner)  <==> fromPartToWholeWithoutTheTroll(oo,owner,pivot);
    assert fromPartToWholeWithoutTheTroll(oo,owner,pivot);
    assert strictlyInside(seed,pivot);
    assert inside(oo,owner) && (ownerAvoidingAlt(oo,pivot,owner));
    assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);
    assert ownerAvoidingAlt(seed,pivot,owner);
    assert ownerAvoidingAlt(seed,pivot,owner)  <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);

    return;
   }

    assert not( strictlyInside(seed,pivot) && (exists oo <- seed.owner :: (inside(oo,owner) && (ownerAvoidingAlt(oo,pivot,owner)))) );

   assert not( fromPartToWholeWithoutTheTroll(seed,owner,pivot) );
assert owner !in collectObjectOwnerAvoiding(seed,pivot);


   assert not( ownerAvoidingAlt(seed,pivot,owner) );


assert  ownerAvoidingAlt(seed,pivot,owner)  <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);
} //end outsideAvoiding_RESULT


//   assert not( fromPartToWholeWithoutTheTroll(seed, owner, pivot) );
//
// assert ownerAvoidingAlt(seed, owner, pivot) == fromPartToWholeWithoutTheTroll(seed,owner,pivot);



lemma LIZ_TRUSSSSS(soup : Owner, pivot : Object)
   decreases allAMFOs(soup), 5

   requires forall o <- soup :: o.Ready()
   ensures collectOwnerAvoiding(soup,pivot) >= collectOutsideAvoiding(soup,pivot)
   ensures forall x <- collectOutsideAvoiding(soup,pivot) :: outside(x,pivot) //*\\ //*\\
//THTH doesn't work -     ensures exists x <- soup :: exists y <- x.AMFO :: fromPartToWholeWithoutTheTroll(x,y,pivot)
    ensures forall x <- collectOwnerAvoiding(soup,pivot) | outside(x,pivot) :: x in collectOutsideAvoiding(soup,pivot)
    ensures forall x <- collectOutsideAvoiding(soup,pivot) :: x in collectOwnerAvoiding(soup,pivot)
{
 if (soup == {}) {  assert collectOwnerAvoiding(soup,pivot) == {} == collectOutsideAvoiding(soup,pivot); return; }

 forall o <- soup, x <- collectObjectOwnerAvoiding(o,pivot) | outside(x,pivot) ensures (x in collectObjectOutsideAvoiding(o,pivot))
   {  LIZ_TRUZZZZZ(o,pivot);  }

forall o : Object <- soup, x : Object <- collectObjectOutsideAvoiding(o,pivot) ensures (x in collectObjectOwnerAvoiding(o,pivot))
   {  assert outside(x,pivot);
      assume x.Ready();
     LIZ_TRUZZZZZ(o,pivot);  }

}


lemma LIZ_TRUZZZZZ(o : Object, pivot : Object)
//confirmed proved 12Nov2026, dunno why regression often fails.
  decreases o.AMFO, 3
   requires o.Ready()
    ensures collectObjectOwnerAvoiding(o,pivot) >= collectObjectOutsideAvoiding(o,pivot)
    ensures (set x <- collectObjectOwnerAvoiding(o,pivot) | outside(x,pivot) :: x) == collectObjectOutsideAvoiding(o,pivot)
{
  if (outside(o,pivot)) { return; }
  if (o == pivot) { return; }

  forall x <- collectObjectOwnerAvoiding(o,pivot)
         ensures ( outside(x,pivot)) <==> (x in collectObjectOutsideAvoiding(o,pivot) )
       {
        assume o.Ready(); assume pivot.Ready();
        CROSBY(o,pivot);
//        RUNCORN2(o,pivot);
       }
  assert ({o}+collectOwnerAvoiding(o.owner,pivot)) >= (collectOutsideAvoiding(o.owner,pivot));
}


lemma NADINE_DORRIES(soup : Owner, pivot : Object)
   decreases allAMFOs(soup), 5
   requires forall o <- soup :: o.Ready()
    ensures collectOutsideAvoiding(soup,pivot) <=
        (set x <- collectOwnerAvoiding(soup,pivot) | outside(x,pivot))
{
 if (soup == {}) { return; }

 LIZ_TRUSSSSS(soup,pivot);
assert collectOwnerAvoiding(soup,pivot) >= collectOutsideAvoiding(soup,pivot);

assert forall r <- collectOutsideAvoiding(soup,pivot) :: outside(r,pivot);
}

///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

lemma {:verify false} XXXFROM_NO_PIVOT(soup0 : Owner, soup1 : Owner, pivot : Object)
  decreases allAMFOs(soup1), 2
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()

   requires flatten(soup0) >= flatten(soup1)

   requires pivot !in flatten(soup0)
    ensures pivot !in flatten(soup1)

    ensures collectOutsideAvoidingFrom(soup0,soup1,pivot) >= collectOutsideAvoidingFrom(soup1,soup1,pivot)
    ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
{
  PUDSEY(soup0,soup1,pivot);
  assert trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot);
  assert forall x <- flatten(soup1) :: exists seed <- soup1 :: inside(seed, x);
  assert forall x <- flatten(soup1) :: exists seed <- soup0 :: inside(seed, x);
  assert forall x <- flatten(soup0) :: exists seed <- soup0 :: inside(seed, x);
}


lemma {:verify false} XXXFROM_FROM_PIVOT(soup0 : Owner, soup1 : Owner, pivot : Object)
///soup1 is soup1;  soup0 is soup0 (or soup1)
   decreases allAMFOs(soup1), 2
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()

   requires flatten(soup0) >= flatten(soup1)

   requires pivot in flatten(soup1)
    ensures pivot in flatten(soup0)

    ensures collectOutsideAvoidingFrom(soup0,soup1,pivot) >= collectOutsideAvoidingFrom(soup1,soup1,pivot)
    ensures collectOutsideAvoiding(soup0,pivot)   >= collectOutsideAvoiding(soup1,pivot)
{
  // assert forall x <- flatten(soup1) ::
  //    exists seed <- soup1 :: fromPartToWholeWithoutTheTroll(seed,x,pivot);

}



lemma {:verify false} XXXFROM_SOUP0_PIVOT(soup0 : Owner, soup1 : Owner, pivot : Object)
///soup1 is soup1;  soup0 is soup0 (or soup1)
   decreases allAMFOs(soup1), 2
   requires forall o <- soup0 :: o.Ready()
   requires forall o <- soup1 :: o.Ready()
   requires flatten(soup0) >= flatten(soup1)

   requires pivot in flatten(soup0)
//    ensures pivot !in flatten(soup0)

    ensures collectOutsideAvoidingFrom(soup0,soup1,pivot) >= collectOutsideAvoidingFrom(soup1,soup1,pivot)
    ensures collectOutsideAvoiding(soup0,pivot)   >= collectOutsideAvoiding(soup1,pivot)
{
  // assert forall x <- flatten(soup1) ::
  //    exists seed <- soup1 :: fromPartToWholeWithoutTheTroll(seed,x,pivot);

}


lemma SUPA_TROLL(soup0 : Owner, soup1 : Owner, pivot : Object)
   decreases allAMFOs(soup1), 2
   requires forall o <- soup0 :: o.Ready()
   requires forall o <- soup1 :: o.Ready()
   requires flatten(soup0) >= flatten(soup1)

//   requires pivot in flatten(soup0)
   requires trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot)
    ensures collectOutsideAvoidingFrom(soup0,soup1,pivot) >= collectOutsideAvoidingFrom(soup1,soup1,pivot)
{
  // assert forall x <- flatten(soup1) ::
  //    exists seed <- soup1 :: fromPartToWholeWithoutTheTroll(seed,x,pivot);

}



function collectOutsideAvoidingFrom(soup0 : Owner, soup1 : Owner, pivot : Object) : (rv : set<Object>)
///gets all outside owners - starting soup1 soup1 avoiding the pivot and a  ny owners reachable ONLY through that.
///soup1 is soup1;  soup0 is soup0 (or soup1)
   decreases allAMFOs(soup1), 2
   requires forall o <- soup0 :: o.Ready()
   requires forall o <- soup1 :: o.Ready()
   requires flatten(soup0) >= flatten(soup1) ///?sure about this?
    ensures forall r <- rv :: outside(r,pivot)
    ensures forall r <- rv :: r in flatten(soup0)
    { collectOutsideAvoiding(soup1,pivot) }

//KJX    ensures forall seed <- soup, r <- seed.AMFO :

function collectOutsideAvoiding(soup : Owner, pivot : Object) : (rv : set<Object>)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
    ensures forall r <- rv :: outside(r,pivot)
    ensures forall r <- rv :: r in flatten(soup)
//KJX    ensures forall seed <- soup, r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
    { (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,pivot) :: ooo) }

function collectObjectOutsideAvoiding(o : Object, pivot : Object) : (rv : set<Object>)
///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
  decreases o.AMFO, 1
   requires o.Ready()
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- rv :: inside(o,r)
    ensures forall r <- rv :: outside(r,pivot)
//KJX    ensures forall r <- o.AMFO :: fromPartToWholeWithoutTheTroll(o,r,pivot)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    { if (outside(o,pivot)) then (o.AMFO)
        else if (o == pivot) then ({})
          else (collectOutsideAvoiding(o.owner,pivot)) }
///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////


lemma DECREASE_SETS(a : Owner, b : Owner)
   requires a >= b
   requires not (a == b)
    ensures a > b
{}

lemma DECREASE_ME(soup : Owner, pivot : Object, m : Klon)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
///FUCK!! verified  29Nov2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
    {
      // assert m.Calid();
      // assert klonCalid(m);
      // assert klonAllLines(m);
      // assert forall o <- m.m.Keys :: klonLine(o,m.m[o],m);

      forall o <- soup ensures (
       true
      )
        {
          assert klonLine(o,m.m[o],m);
          assert allAMFOs(soup) >= o.AMFO;
          assert 3 > 2;
          assert allAMFOs(soup) nonincreases to o.AMFO;
          assert 3 decreases to 2;


          if (allAMFOs(soup) == o.AMFO)
           {
            assert allAMFOs(soup) >= o.AMFO;
            assert allAMFOs(soup) == o.AMFO;
            assert (allAMFOs(soup), 3 decreases to o.AMFO, 2);
           }
           else
           {
            assert allAMFOs(soup) >= o.AMFO;
            assert not( (allAMFOs(soup) == o.AMFO) );
            DECREASE_SETS(  allAMFOs(soup) ,  o.AMFO  );
            assert allAMFOs(soup) > o.AMFO;
            assert allAMFOs(soup) decreases to o.AMFO;
            assert 3 decreases to 2;
            assert (allAMFOs(soup), 3 decreases to o.AMFO, 2);
           }





             var lrv := LcollectObjectOutsideAvoiding(o,pivot,m);
        }
       }




lemma D2CREASE_SETS(soup : Owner, o : Object)
   requires o in soup
//   requires not( soup == {o} )
    ensures allAMFOs(soup) nonincreases to o.AMFO
{}

lemma D2CREASE_ME(soup : Owner, pivot : Object, m : Klon)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
///FUCK!! verified  29Nov2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
    {
      // assert m.Calid();
      // assert klonCalid(m);
      // assert klonAllLines(m);
      // assert forall o <- m.m.Keys :: klonLine(o,m.m[o],m);

      forall o <- soup ensures (
       true
      )
        {
          assert klonLine(o,m.m[o],m);
          assert allAMFOs(soup) >= o.AMFO;
          assert 3 > 2;
          assert allAMFOs(soup) nonincreases to o.AMFO;
          assert 3 decreases to 2;


          if (allAMFOs(soup) == o.AMFO)
           {
            assert allAMFOs(soup) >= o.AMFO;
            assert allAMFOs(soup) == o.AMFO;
            assert (allAMFOs(soup), 3 decreases to o.AMFO, 2);
           }
           else
           {
            assert allAMFOs(soup) >= o.AMFO;
            assert not( (allAMFOs(soup) == o.AMFO) );
            D2CREASE_SETS( soup,  o );
            assume allAMFOs(soup) > o.AMFO;
            assert allAMFOs(soup) decreases to o.AMFO;
            assert 3 decreases to 2;
            assert (allAMFOs(soup), 3 decreases to o.AMFO, 2);
           }

             var lrv := LcollectObjectOutsideAvoiding(o,pivot,m);
        }
       }


lemma D3CREASE_AMFO(o : Object)
    ensures allAMFOs({o}) == o.AMFO
{}


lemma D3CREASE_SETS(soup : Owner, o : Object)
   requires o in soup
//   requires not( soup == {o} )
    ensures allAMFOs(soup) nonincreases to allAMFOs({o})
    ensures (allAMFOs(soup), 3 decreases to allAMFOs({o}), 2)
{}

lemma D3CREASE_ME(soup : Owner, pivot : Object, m : Klon)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
///FUCK!! verified  29Nov2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
    {
      // assert m.Calid();
      // assert klonCalid(m);
      // assert klonAllLines(m);
      // assert forall o <- m.m.Keys :: klonLine(o,m.m[o],m);

      forall o <- soup ensures (
       true
      )
        {
          // assert klonLine(o,m.m[o],m);
          // assert allAMFOs(soup) >= o.AMFO;
          // assert 3 > 2;
          // assert allAMFOs(soup) nonincreases to o.AMFO;
          // assert 3 decreases to 2;
          var lrv := LcollectObjectOutsideAvoiding(o,pivot,m);
        }
       }




lemma LcollectOutsideAvoiding(soup : Owner, pivot : Object, m : Klon) returns (rv : Owner)
///gets all outside owners - avoiding the pivot and any owners reachable ONLY through that.
///FUCK!! verified  29Nov2026 --- really?? cos do3ns't work now! 01Dec2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
    ensures rv == collectOutsideAvoiding(soup,pivot)
    ensures forall r <- rv :: outside(r,pivot)
    ensures forall r <- rv :: r in flatten(soup)
    //KJX    ensures forall seed <- soup, r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
    ensures rv == collectOutsideAvoiding(soup,m.o)
    ensures rv == collectOutsideAvoiding(mapThruKlon(soup,m),m.c)
    {
      assert m.Calid();
      assert klonCalid(m);
      assert klonAllLines(m);
      assert forall o <- m.m.Keys :: klonLine(o,m.m[o],m);

      rv := collectOutsideAvoiding(soup,pivot);
      forall o <- soup ensures (
        collectObjectOutsideAvoiding(o,pivot) ==  collectObjectOutsideAvoiding(m.m[o],m.c)
      )
        {
          assert soup > {};
          assert klonLine(o,m.m[o],m);
          assert allAMFOs(soup) >= o.AMFO;
          assert 3 > 2;
          D3CREASE_SETS(soup,o);
   assert (allAMFOs(soup), 3 decreases to allAMFOs({o}), 2);
   assert o.Ready();
   assert m.Calid();
   assert m.o == pivot;
   assert m.objectInKlon(o);
   assert klonLine(o,m.m[o],m);
             var lrv := LcollectObjectOutsideAvoiding(o,pivot,m);
          assert lrv ==  collectObjectOutsideAvoiding(o,pivot) == collectObjectOutsideAvoiding(m.m[o],m.c);
        }

      forall o <- soup ensures (
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
      )
        {
          assert collectObjectOutsideAvoiding(o,pivot) == collectObjectOutsideAvoiding(m.m[o],m.c);
          assert collectObjectOutsideAvoiding(o,m.o)   == collectObjectOutsideAvoiding(m.m[o],m.c);
        }



///the magic lines?
// assert forall oo <- soup :: (set ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- (set x <- collectStrictlyInside({oo},pivot)) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
//

    assert forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c);

// MULDOON009(soup,pivot,
//   (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo),
//   (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo),
//   m);


          assert forall o <- soup ::
                 (set ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
                 (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

//FUCKRD--vvvvv
          // assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
          //        (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

//FUCKRD--vvvvv
          assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
                 (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//FUCKRD--vvvvv
          assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
                 (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);

       }






lemma MULDOON007(soup : Owner, pivot : Object, m : Klon)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)

  //  requires forall o <- soup ::
  //                (set ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
  //                (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
    {

///the magic lines?
// assert forall oo <- soup :: (set ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- (set x <- collectStrictlyInside({oo},pivot)) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo);


          //actually works :-)  //doesnt mean much...
          assert forall o <- soup ::
                 (set ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
                 (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

          assert forall o <- soup ::
                 (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) <=
                             collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF
          assert forall o <- soup ::
                 (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) >=
                             collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF
          assert forall o <- soup ::
                 (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
                             collectObjectOutsideAvoiding(o,m.o);  //REAL MEN R TUFF

          assert (set o <- soup :: (set ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo)) ==
                 (set o <- soup :: (set ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo));
    }

//  assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(o,m.o)) :: ooo) ==
//         (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(m.m[o],m.c)) :: ooo);
//
//           assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(o,m.o)) :: ooo) ==
//                  (set o <- soup,        ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo);
//
//           assert (set o <- soup, ooo <- (set x <- collectObjectOutsideAvoiding(m.m[o],m.c)) :: ooo) ==
//                  (set o <- soup,        ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);


//doesnt work
            //  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) <=
            //         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
            //  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) >=
            //         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
            //  assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o)      :: ooo) ==
            //         (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//         assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo) ==
//                (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);
//
//         assert (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);

// //FUCKRD--vvvvv
//           assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                  (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
// //FUCKRD--vvvvv
//           assume (set o <- soup, ooo <- collectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//                  (set c <- mapThruKlon(soup,m), ooo <- collectObjectOutsideAvoiding(c,m.c) :: ooo);
//






lemma MULDOON008(soup : Owner, pivot : Object, m : Klon)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)

    {
//       var omo := (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
//       var cmc := (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//       assert omo == cmc;     //works down to here but not further on
//       cant obviously export the result.

    forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
       ensures (x in  (set o <- soup, ooo <- collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo))
         {
           assert exists e <- soup :: x in collectObjectOutsideAvoiding(e,m.o);
           var e :| e in soup && (x in collectObjectOutsideAvoiding(e,m.o));
           assert collectObjectOutsideAvoiding(e,m.o) == collectObjectOutsideAvoiding(m.m[e],m.c);
           assert x in collectObjectOutsideAvoiding(m.m[e],m.c);
           assert x in (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
         }

   //wont verify because usual crap reasons
    // assert forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
    //    ::  (x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo));
    }

    // forall  x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
    //    ensures (x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo))
    //      {
    //        assert exists e <- soup :: x in collectObjectOutsideAvoiding(e,m.o);
    //        var e :| e in soup && (x in collectObjectOutsideAvoiding(e,m.o));
    //        assert collectObjectOutsideAvoiding(e,m.o) == collectObjectOutsideAvoiding(m.m[e],m.c);
    //        assert x in collectObjectOutsideAvoiding(m.m[e],m.c);
    //        assert x in (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
    //      }

//       assert forall x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo) ::
//               x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);
//
//       assert forall x <- (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo) ::
//               x in  (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
//
//       assert (set o <- soup, ooo <-  coll/lectObjectOutsideAvoiding(o,m.o) :: ooo) ==
//              (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);


    ///dafny idea = deafine Lone(or whaver) as a set wtih 0,,1 members :-)  val gets the value out??


lemma MULDOON009(soup : Owner, pivot : Object, omo : Owner, cmc : Owner, m : Klon)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)

   requires omo == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo)
   requires cmc == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo)

    ensures omo == cmc

    {
      assert omo == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(o,m.o) :: ooo);
      assert cmc == (set o <- soup, ooo <-  collectObjectOutsideAvoiding(m.m[o],m.c) :: ooo);

      assert omo == cmc;

      assert omo == collectOutsideAvoiding(soup,m.o);
      assert cmc == collectOutsideAvoiding(mtk(soup,m),m.c);
    }




lemma MULDOON002(a : Owner, b : Object, m : Klon)
 requires a <= m.m.Keys
 requires b in m.m.Keys
  ensures mapThruKlon(a,m)+{m.m[b]} == mapThruKlon(a+{b},m)
{}


lemma MULDOON003(a : Owner, b : Owner, m : Klon)
 requires a <= m.m.Keys
 requires b <= m.m.Keys
  ensures mapThruKlon(a,m)+mapThruKlon(b,m) == mapThruKlon(a+b,m)
{}



lemma MULDOON004(soup : Owner, s : Object, pivot : Object)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires s.Ready()
   requires s !in soup

   ensures collectOutsideAvoiding(soup+{s},pivot) == collectOutsideAvoiding(soup,pivot) + collectObjectOutsideAvoiding(s,pivot)
   {}




lemma MULDOON005(soup : Owner, s : Object, m : Klon)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2, 5
   requires forall o <- soup :: o.Ready()
   requires s.Ready()
   requires s !in soup
   requires m.Calid()
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys
   requires m.objectInKlon(s)

   requires forall o <- soup ::
            collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
   requires collectObjectOutsideAvoiding(s,m.o) == collectObjectOutsideAvoiding(m.m[s],m.c)
   requires collectOutsideAvoiding(soup,m.o)    == collectOutsideAvoiding(mtk(soup,m),m.c)

   ensures  collectOutsideAvoiding(soup+{s},m.o) == collectOutsideAvoiding(mtk(soup+{s},m),m.c)
{
  MULDOON004(soup,        s,      m.o);
  assert collectOutsideAvoiding(soup+{s},m.o) == collectOutsideAvoiding(soup,m.o) + collectObjectOutsideAvoiding(s,m.o);

  MULDOON004(mtk(soup,m), m.m[s], m.c);
  MULDOON002(soup,s,m);
  assert mtk(soup+{s},m) == mtk(soup,m) + {m.m[s]};
  assert collectOutsideAvoiding(mtk(soup+{s},m),m.c) == collectOutsideAvoiding(mtk(soup,m),m.c) + collectObjectOutsideAvoiding(m.m[s],m.c);
}

lemma MULDOON006(soup : Owner, pivot : Object, m : Klon)
 //equational version of getting from forall o x(o) == x'(o)
 //to set o x(o) == set o x'(o)
 //have made some progress but not all the way - 02Dec2026
  decreases allAMFOs(soup), 2, 10
   requires forall o <- soup :: o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.allInKlon(soup)
   requires soup <= m.m.Keys

   requires forall o <- soup ::
        collectObjectOutsideAvoiding(o,m.o) == collectObjectOutsideAvoiding(m.m[o],m.c)
{
  var s := soup;
  var t : Owner := {};
  var c : Owner := {};
  assert s + t == soup;
  assert s !! t;
  while s != {}
    decreases s
    invariant t <= soup
    invariant s <= soup
    invariant forall o <- t :: o.Ready()
    // invariant c == collectOutsideAvoiding(t,m.o)
    // invariant c == collectOutsideAvoiding(mtk(t,m),m.c)
    invariant s +  t == soup
    invariant s !! t
    invariant forall u <- t :: u.Ready()
  {
    var old_s := s;
    var old_t := t;
    var old_c := c;
    var y : Object;
    y :| y in s;
    assert  collectObjectOutsideAvoiding(y,m.o) == collectObjectOutsideAvoiding(m.m[y],m.c);
    assert s + t == soup;
    assert y in s; assert y !in t;
    s := s - {y};
    //assert (s + t) == (soup - {y});
    //assert s + t == soup;
    assert old_s decreases to s;
    c := c + collectObjectOutsideAvoiding(y,m.o);
    MULDOON004(t,y,m.o);
    MULDOON004(mtk(t,m),m.m[y],m.c);

    assert y !in t;
    MULDOON005(t,y,m);
    t := t + {y};
  }
}


lemma LcollectObjectOutsideAvoiding(o : Object, pivot : Object, m : Klon) returns (rv : Owner)
   ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
  decreases allAMFOs({o}), 2
   requires o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.objectInKlon(o)
   requires klonLine(o,m.m[o],m)
    ensures rv == collectObjectOutsideAvoiding(o,pivot)
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- rv :: inside(o,r)
    ensures forall r <- rv :: outside(r,pivot)
//KJX    ensures forall r <- o.AMFO :: fromPartToWholeWithoutTheTroll(o,r,pivot)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    ensures rv == collectObjectOutsideAvoiding(o,m.o)
    ensures rv == collectObjectOutsideAvoiding(m.m[o],m.c)
    {
       if (outside(o,pivot)) {
           rv := LcollectObjectOutsideAvoiding1(o,pivot,m);
           return;
       }
      if (o == pivot) {
           rv := LcollectObjectOutsideAvoiding2(o,pivot,m);
           return;
       }
       assert not((outside(o,pivot))) && not((o == pivot));
       rv := LcollectObjectOutsideAvoiding3(o,pivot,m);
    }
///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////


lemma LcollectObjectOutsideAvoiding1(o : Object, pivot : Object, m : Klon) returns (rv : Owner)
   ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
//  decreases o.AMFO, 1
  decreases allAMFOs({o}), 1
   requires o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.objectInKlon(o)
   requires klonLine(o,m.m[o],m)
   requires (outside(o,pivot))
    ensures rv == collectObjectOutsideAvoiding(o,pivot)
    ensures rv == collectObjectOutsideAvoiding(m.m[o],m.o)
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- rv :: inside(o,r)
    ensures forall r <- rv :: outside(r,pivot)
//KJX    ensures forall r <- o.AMFO :: fromPartToWholeWithoutTheTroll(o,r,pivot)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    {                  rv := collectObjectOutsideAvoiding(o,pivot);
       assert RV_COOA: rv == collectObjectOutsideAvoiding(o,pivot);
       assert forall r <- rv :: outside(r,pivot);
       assert (outside(o,pivot));
        {
        //opaque {
        assert rv == o.AMFO;
        assert klonLine(o,m.m[o],m);
        assert m.m[o] == o;
        assert rv == m.m[o].AMFO;
        assert rv == collectObjectOutsideAvoiding(m.m[o],m.c);
        assert rv == collectObjectOutsideAvoiding(o,pivot) == collectObjectOutsideAvoiding(m.m[o],pivot);
        return;
        // }
       }
       assert rv == collectObjectOutsideAvoiding(o,pivot) by { reveal RV_COOA; }
       assert rv == collectObjectOutsideAvoiding(m.m[o],m.c);
    }



lemma LcollectObjectOutsideAvoiding2(o : Object, pivot : Object, m : Klon) returns (rv : Owner)
   ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
//  decreases o.AMFO, 1
  decreases allAMFOs({o}), 1
   requires o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.objectInKlon(o)
   requires (o == pivot)
    ensures rv == collectObjectOutsideAvoiding(o,m.o)
    ensures rv == collectObjectOutsideAvoiding(m.m[o],m.c)
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- rv :: inside(o,r)
    ensures forall r <- rv :: outside(r,pivot)
//KJX    ensures forall r <- o.AMFO :: fromPartToWholeWithoutTheTroll(o,r,pivot)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    {                  rv := collectObjectOutsideAvoiding(o,pivot);
       assert RV_COOA: rv == collectObjectOutsideAvoiding(o,pivot);
       assert rv == collectObjectOutsideAvoiding(o,pivot) by { reveal RV_COOA; }
          rv := {};
          assert collectObjectOutsideAvoiding(o,m.o) == {};
          assert collectObjectOutsideAvoiding(m.m[o],m.c) == {};

          assert klonLine(o,m.m[o],m);
          assert o == m.o;
          assert m.m[o] == m.c;

          assert rv == collectObjectOutsideAvoiding(o,pivot) == collectObjectOutsideAvoiding(m.m[o],m.c);
          return;

      assert false;
     }



///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

lemma LcollectObjectOutsideAvoiding3(o : Object, pivot : Object, m : Klon) returns (rv : Owner)
   ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
  decreases allAMFOs({o}), 1
   requires o.Ready()
   requires m.Calid()
   requires m.o == pivot
   requires m.objectInKlon(o)
   requires klonLine(o,m.m[o],m)
   requires not((outside(o,pivot))) && not((o == pivot))
    ensures rv == collectObjectOutsideAvoiding(o,pivot)
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- rv :: inside(o,r)
    ensures forall r <- rv :: outside(r,pivot)
//KJX    ensures forall r <- o.AMFO :: fromPartToWholeWithoutTheTroll(o,r,pivot)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
    ensures rv == collectObjectOutsideAvoiding(o,pivot)
    ensures rv == collectObjectOutsideAvoiding(m.m[o],m.c)
    {
      assert strictlyInside(o,pivot); assert strictlyInside(o, m.o);
      assert strictlyInside(m.m[o], m.c);
      rv  := collectObjectOutsideAvoiding(o,pivot);
      assert o !in rv;
      assert m.m[o] !in collectObjectOutsideAvoiding(m.m[o],m.c);
      assert m.m[o].owner == mapThruKlon(o.owner,m);
         var gro := LcollectOutsideAvoiding(o.owner, pivot, m);
      assert rv == gro;
      assert collectObjectOutsideAvoiding(o,pivot) == collectOutsideAvoiding(o.owner,pivot);
      assert collectObjectOutsideAvoiding(m.m[o],m.c) == collectOutsideAvoiding(m.m[o].owner,m.c);
      assert collectOutsideAvoiding(o.owner,pivot) == collectOutsideAvoiding(m.m[o].owner,m.c);
      assert collectObjectOutsideAvoiding(o,pivot) == collectObjectOutsideAvoiding(m.m[o],m.c) == rv;
     }


///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////
///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////
///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

//
//  FOOKING 'ELL
//
// lemma {:timeLimit 10} FUCKER_ZUCKER(soup : Owner, pivot : Object, left : Owner, rite : Owner)
// //  decreases allAMFOs(soup), 2
//    requires forall o <- soup :: o.Ready()
//    requires pivot.Ready()
//    requires left == collectOwnerAvoiding(soup,pivot)
//    requires rite == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
//
//     ensures left <= rite
//     ensures left >= rite
//     ensures left == rite
//     {
//       if (soup == {})
//         {
//           assert left == {};
//           assert rite == {};
//           assert left == rite;
//           return;
//         }
//
//       if (GroundSingleton(soup))
//         {
//           var consommee := ExtractFromSingleton(soup);
//           assert {consommee} == soup;
//           assert collectOwnerAvoiding({consommee},pivot) == left;
//           assert (set o <- {consommee}, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo) == rite;
//
//           assert left == rite;
//           return;
//         }
//
// assert not(GroundSingleton(soup));
//       assert soup > {};
// //        var consommee :| (consommee in soup) && (soup decreases to {consommee});
//           var consommee :| (consommee in soup) && (allAMFOs(soup) decreases to allAMFOs({consommee}));
//           assert {consommee} <= soup;
//
// assert not(GroundSingleton(soup));
// assert (soup - {consommee}) > {};
// assert soup decreases to {consommee};
// assert allAMFOs(soup) > allAMFOs({consommee});
// assert allAMFOs(soup) decreases to allAMFOs({consommee});
//
//           var lift := collectOwnerAvoiding({consommee},pivot);
//           var ryte := (set o <- {consommee}, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo);
//           assert ryte == (set ooo <- collectObjectOwnerAvoiding(consommee,pivot) :: ooo);
//           // assert ryte == (set o <- {consommee} ::
//           //     (set ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo));
//
//           assert forall o : Object <- {consommee} :: o.Ready();
//           assert pivot.Ready();
//           assert lift == collectOwnerAvoiding({consommee},pivot);
//           assert ryte == (set o <- {consommee}, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo);
//          // FUCKER_ZUCKER({consommee}, pivot, lift, ryte);
//           assume lift == ryte;
//
//
//
//       assert left <= rite;
//     }
//
//
//
//     ensures collectOwnerAvoiding(soup,pivot) <= (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
//     ensures collectOwnerAvoiding(soup,pivot) >= (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
//     ensures collectOwnerAvoiding(soup,pivot) == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)


///the magic lines?
// assert forall oo <- soup :: (set ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set ooo <- flownerStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- (set x <- collectStrictlyInside({oo},pivot)) :: ooo) == (set oo <- soup, ooo <- flownerStrictlyInside({oo},pivot) :: ooo);
// assert (set oo <- soup, ooo <- collectStrictlyInside({oo},pivot) :: ooo) == (set oo <- soup, ooo <- flownerStrictlyInside({oo},pivot) :: ooo);
//




lemma {:timeLimit 10} FUCKER_WUCKER(owner : Object, soup : Owner, pivot : Object)
  decreases allAMFOs(soup), 2
   requires forall owner <- soup :: owner.Ready()
   requires AllReady(flatten(soup))
   requires pivot.Ready()
   requires owner in flatten(soup)
   requires outside(owner,pivot) //could be pivotly
    ensures owner  in flownerPivotlyOutside(soup, pivot)
    ensures owner  in flownerOutside(soup, pivot)

   requires owner !in collectBeyondPivot(soup,pivot)
    ensures owner !in flattenOnlyPivot(soup,pivot)
    ensures owner !in flownerOnlyPivot(soup,pivot)
{
  var sOP := collectBeyondPivot(soup,pivot);
  assert owner !in sOP;
  ONLY_PIVOT(soup,pivot,sOP);
  FLOWNER_DISJOINT(soup, pivot);
  FLOWNER_CONJOINT(soup,pivot,
  flownerOutsidePivot(soup,pivot),
  flownerOnlyPivot(soup,pivot),
  flownerExceptPivot(soup,pivot));
  FLOWNER_JOINT(soup,pivot,
  flownerOutsidePivot(soup,pivot),
  flownerOnlyPivot(soup,pivot),
  flownerExceptPivot(soup,pivot));

   assert owner !in flownerOnlyPivot(soup,pivot);
}


lemma {:timeLimit 10} FUKKED_FUCKER(soup : Owner, pivot : Object)
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires AllReady(flatten(soup))
   {

    forall seed <- soup, owner <- seed.AMFO ensures (true) //by
     {
       PART_INSIDE_OWNER(soup,pivot);
       assert ownerExceptPivot(seed,pivot,owner)  ==> not(ownerOnlyPivot(seed,pivot,owner));
      //  assert ownerExceptPivot(seed,pivot,owner) <==  not(ownerOnlyPivot(seed,pivot,owner));
//       assert ownerExceptPivot(seed,pivot,owner) <==> not(ownerOnlyPivot(seed,pivot,owner));
//       assert ownerExceptPivot(seed,pivot,owner)  !=      ownerOnlyPivot(seed,pivot,owner);



      //  assert ownerOutside(seed,pivot,owner)  ==> not(ownerOnlyPivot(seed,pivot,owner));
      // assert ownerOutside(seed,pivot,owner) <==  not(ownerOnlyPivot(seed,pivot,owner));


       assert ownerStrictlyOutside(seed,pivot,owner)  ==> not(ownerOnlyPivot(seed,pivot,owner));
      //  assert ownerStrictlyOutside(seed,pivot,owner) <==  not(ownerOnlyPivot(seed,pivot,owner));


      //  assert ownerOutsidePivot(seed,pivot,owner)  ==> not(ownerOnlyPivot(seed,pivot,owner));
      // assert ownerOutsidePivot(seed,pivot,owner) <==  not(ownerOnlyPivot(seed,pivot,owner));


      // assert ownerPivotlyOutside(seed,pivot,owner)  ==> not(ownerOnlyPivot(seed,pivot,owner));
      // assert ownerPivotlyOutside(seed,pivot,owner) <==  not(ownerOnlyPivot(seed,pivot,owner));

     }
   }

lemma {:timeLimit 10} HEY_FUCKER(soup : Owner, pivot : Object)
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires AllReady(flatten(soup))
    ensures collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) <= flownerPivotlyOutside(soup,pivot)
   {
      var shortCut := collectBeyondPivot(soup,pivot);
      // LEMMA_collectBeyondPivot1(soup,pivot,shortCut);
      // assert forall r <- shortCut :: pivotlyOutside(r,pivot);
      // assert forall r <- shortCut :: r in flatten(soup);

      var maybePivot := if (pivot in flatten(soup)) then {pivot} else {};

     if (pivot in flatten(soup)) { assert maybePivot == {pivot}; }

      FLOWNER_SHORTCUT_OnlyBeyond(soup,pivot,shortCut);
      ONLY_PIVOT(soup,pivot,shortCut);

      assert collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot) == flownerOnlyPivot(soup,pivot) ;

      assert                                      collectBeyondPivot(soup,pivot) <= flownerPivotlyOutside(soup,pivot);
      assert collectOutsideAvoiding(soup,pivot)                                 <= flownerPivotlyOutside(soup,pivot);
      assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) <= flownerPivotlyOutside(soup,pivot);

//    assert forall x <- flownerPivotlyOutside(soup,pivot) :: ((x == pivot) || outside(x,pivot));
      assert forall x <- flownerPivotlyOutside(soup,pivot) :: (pivotlyOutside(x,pivot));

      forall  x <- flownerPivotlyOutside(soup,pivot) ensures (x == pivot) || outside(x,pivot)
            {
                PIVOTLY_COME_OUTSIDE(x,pivot);
            }
//      assert forall x <- flownerPivotlyOutside(soup,pivot) :: not(strictlyInside(x,pivot));
 assert forall x <- flownerPivotlyOutside(soup,pivot) :: ((x == pivot) || outside(x,pivot));

  if (pivot in flatten(soup)) {
    assert pivot in collectBeyondPivot(soup,pivot);
    assert collectBeyondPivot(soup,pivot) == pivot.AMFO;
    assert pivot.AMFO <= flownerPivotlyOutside(soup,pivot);
    assert collectBeyondPivot(soup,pivot) <= flownerPivotlyOutside(soup,pivot);

        forall x <- flownerPivotlyOutside(soup,pivot) ensures (true)
          {

//              assert x in collectBeyondPivot(soup,pivot) + collectOutsideAvoiding(soup,pivot);

              if (x in pivot.AMFO) {
                assert (x in collectBeyondPivot(soup,pivot));
                  } else {
                assert pivotlyOutside(x,pivot);
                assert pivot in pivot.AMFO;
                assert x !in pivot.AMFO;
                assert x != pivot;
                assert outside(x,pivot);
                assert (x !in collectBeyondPivot(soup,pivot));
///                SET_SPLIT(x, collectBeyondPivot(soup,pivot), collectOutsideAvoiding(soup,pivot));
      //          assert (x in collectOutsideAvoiding(soup,pivot));
                  }
          }

  } else {
    assert (pivot !in flatten(soup));
    assert collectBeyondPivot(soup,pivot) == {};
  }

 assert (collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot)) <= flownerPivotlyOutside(soup,pivot);

   }

      // forall x <- flownerPivotlyOutside(soup,pivot)
      //   ensures (
      //      || (x in collectOutsideAvoiding(soup,pivot))
      //      || (x in collectBeyondPivot(soup,pivot))
      //   )  {
      //     if (x !in collectOutsideAvoiding(soup,pivot))
      //       {
      //         assert x in flownerPivotlyOutside(soup,pivot);
      //         assert pivotlyOutside(x,pivot);
      //         if (x == pivot) { assert pivot in flownerPivotlyOutside(soup,pivot);
      //                           assert pivot in flownerAll(soup);
      //                           assert pivot in collectBeyondPivot(soup,pivot); }
      //                   else { assert x in flownerPivotlyOutside(soup,pivot);
      //                          assert pivotlyOutside(x,pivot);
      //                          assert x != pivot;
      //                          FUK_DA_POLICE(x,pivot);
      //                          assert outside(x,pivot);
      //                          assert x in flownerAll(soup);
      //                          assert x !in collectOutsideAvoiding(soup,pivot);
      //                          assert x in collectBeyondPivot(soup,pivot); }   //breaks
      //         assert  (x in collectBeyondPivot(soup,pivot));
      //       }
      //   }

//BUGGER THIS - can we do this with preexiting definitions?



// if (pivot in flatten(soup))  {
//       assert maybePivot == {pivot};
//       assert collectBeyondPivot(soup,pivot) == pivot.AMFO;
//
//       assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) >= flownerPivotlyOutside(soup,pivot);
// } else {
//     assert pivot !in flatten(soup);
//     assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) >= flownerPivotlyOutside(soup,pivot);
//     assert maybePivot == {};
//     assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) >= flownerPivotlyOutside(soup,pivot);
//     assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) == flownerPivotlyOutside(soup,pivot);
// }


      // assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) == flownerPivotlyOutside(soup,pivot);

      // assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) == flownerPivotlyOutside(soup,pivot);
      // assert collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) == flownerPivotlyOutside(soup,pivot);






lemma AVOIDING_AVOIDANCE(part : Object, whole : Object,  pivot : Object)
  // outsideAvoiding == outsideAvoidingAlt
 //why clean your flat when you can AVOID IT ALL?
   decreases part.AMFO, 2
    requires part.Ready()
    requires whole.Ready()
    requires inside(part,whole)
     ensures outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole)
 {

    if ((part == pivot) || (whole == pivot))
    {
       assert not(outsideAvoiding(part,pivot,whole));
       assert not(outsideAvoidingAlt(part,pivot,whole));
       assert outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);
       return;
    }

    assert ((part != pivot) && (whole != pivot));

    if (part == whole) {

          assert outside(part,pivot) == outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);
          return;
    }

    assert part != pivot;
    assert whole != pivot;
    assert whole != part;
    assert {part} !! {whole} !! {pivot};


    assert strictlyInside(part,whole);

    assert not((part == whole) &&    (outside(part,pivot)));    //defn outsideAvoiding
    assert     (part != whole) || not(outside(part,pivot));

    if (outside(part,pivot)) {
      assert outsideAvoiding(part,pivot,whole);
       assert collectObjectOutsideAvoiding(part,pivot) == part.AMFO;
       assert part in part.AMFO;
       assert whole in part.AMFO;
       assert outsideAvoidingAlt(part,pivot,whole);
       assert outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);
       return;
    }

    if (inside(whole,pivot)) {
       assert forall r <- collectObjectOutsideAvoiding(part,pivot) :: outside(r,pivot);
       assert not(outsideAvoiding(part,pivot,whole));
       assert outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);
       return;
    }

    assert strictlyInside(part,whole);
    assert inside(part,pivot);
    assert part != pivot;
    FUCKED_Inside_to_Strictly(part,pivot);
    assert strictlyInside(part,pivot);

    insideFUCKINGowner(part, whole);
    assert exists oo <- part.owner :: (part == whole) || (exists oo <- part.owner :: inside(oo,whole));
    assert exists oo <- part.owner :: (exists oo <- part.owner :: inside(oo,whole));

    forall oo <- part.owner | inside(oo,whole)  ensures (outsideAvoiding(oo,pivot,whole) == outsideAvoidingAlt(oo,pivot,whole))  {
        AVOIDING_AVOIDANCE(oo,whole,pivot);
//        assume outsideAvoiding(oo,pivot,whole) == outsideAvoidingAlt(oo,pivot,whole);   ///ASSUME FUCKED EVIL
          assert outsideAvoiding(oo,pivot,whole) == (whole in collectObjectOutsideAvoiding(oo,pivot));
        }

    assert forall oo <- part.owner |  inside(oo,whole)  :: outsideAvoiding(oo,pivot,whole) == outsideAvoidingAlt(oo,pivot,whole);


    if (outsideAvoiding(part,pivot,whole)) {
        assert  not(  outside(part,pivot) && inside(part,whole)  );
        assert strictlyInside(part,pivot);


        assert  whole in collectObjectOutsideAvoiding(part,pivot);

      assert outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);
      return;
    }


    assert not( (outsideAvoiding(part,pivot,whole)) );


assert not(
        || (outside(part,pivot) && inside(part,whole))
        || (strictlyInside(part,pivot) && (exists oo <- part.owner :: (inside(oo,whole) && (outsideAvoiding(oo,pivot,whole)))))
);

assert strictlyInside(part,pivot);
assert not(outside(part,pivot) && inside(part,whole));
assert not(exists oo <- part.owner :: (inside(oo,whole) && (outsideAvoiding(oo,pivot,whole))));
assert forall oo <- part.owner :: not( (inside(oo,whole) && (outsideAvoiding(oo,pivot,whole))) );
assert forall oo <- part.owner :: not(inside(oo,whole))  ||  not(outsideAvoiding(oo,pivot,whole));

assert inside(whole,whole);
// assert not(outsideAvoiding(whole, whole, pivot));



    forall oo <- part.owner | inside(oo,whole)  ensures (outsideAvoiding(oo,pivot,whole) == (whole in collectObjectOutsideAvoiding(oo,pivot)))  {
        AVOIDING_AVOIDANCE(oo,whole,pivot);
//        assume outsideAvoiding(oo,pivot,whole) == outsideAvoidingAlt(oo,pivot,whole);   ///ASSUME FUCKED EVIL
          assert outsideAvoiding(oo,pivot,whole) == (whole in collectObjectOutsideAvoiding(oo,pivot));
        }


assert forall oo <- part.owner :: whole !in collectObjectOutsideAvoiding(oo,pivot);
assert whole != part;


//     assert not(outside(part,pivot) && inside(part,whole));
//     assert not (exists oo <- part.owner :: (inside(oo,whole) && (outsideAvoiding(oo,pivot,whole))));
//     assert forall oo <- part.owner :: not(inside(oo,whole) && (outsideAvoiding(oo,pivot,whole)));






    assert whole !in collectObjectOutsideAvoiding(part,pivot);
    assert not( (outsideAvoidingAlt(part,pivot,whole)) );
    assert outsideAvoiding(part,pivot,whole) == outsideAvoidingAlt(part,pivot,whole);

 }

    ///  CORRECT UP TO HERE!  CORRECT UP TO HERE!  CORRECT UP TO HERE!  CORRECT UP TO HERE!  CORRECT UP TO HERE!



lemma FUCKEDEDED(a : bool, b : bool)
   ensures not(a && b) == (not(a) || not(b))
   ensures not(a || b) == (not(a) && not(b))
{}

lemma FUCKinside(part : Object, whole : Object)
//    requires part.Ready() && whole.Ready()
     ensures inside(part,whole) == (part == whole) || (strictlyInside(part,whole))
{
  assume part.Ready() && whole.Ready();
}

lemma insideFUCKINGowner(part : Object, whole : Object)
 //
  requires part.Ready() && whole.Ready()
  requires inside(part,whole)
   ensures (part == whole) || (exists oo <- part.owner :: inside(oo,whole))
   {}

lemma FUCKED_Inside_to_Strictly(part : Object, whole : Object)
    requires inside(part,whole)
    requires part != whole
     ensures strictlyInside(part,whole)
     {
      assume part.Ready() && whole.Ready();
     }

///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

function collectOwnerAvoiding(soup : Owner, pivot : Object) : (rv : set<Object>)
///gets all owners - inside & outsidem, avoiding the pivot and any owners reachabke ONLY through that.
   decreases allAMFOs(soup), 5
   requires forall o <- soup :: o.Ready()
    ensures forall r <- rv :: r in flatten(soup)
    ensures rv <= flatten(soup)
    ensures pivot !in rv
 //   ensures flatten(soup) >= rv >= (flatten(soup) - pivot.AMFO)
    { var rr :=  (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)  ;
   //   MILLION_DOLLAR_DREAM(soup,pivot,rr) ;
    //  assert flatten(soup) >= rr >= (flatten(soup) - pivot.AMFO);
      rr}

function collectObjectOwnerAvoiding(o : Object, pivot : Object) : (rv : set<Object>)
///gets all owners - inside & outsidem, avoiding the pivot and any owners reachabke ONLY through that.
  decreases o.AMFO, 1
   requires o.Ready()
    ensures forall r <- rv :: r in o.AMFO
    ensures o.AMFO >= rv
    ensures forall r <- rv :: inside(o,r)
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv
    ensures outside(o,pivot) ==> (rv == o.AMFO)
//  ensures forall r <- rv :: fromPartToWholeWithoutTheTroll(o,r,pivot);
//  ensures o.AMFO >= rv >= (o.AMFO - pivot.AMFO)
    { if (outside(o,pivot)) then (o.AMFO)
        else if (o == pivot) then ({})
          else ({o}+collectOwnerAvoiding(o.owner,pivot)) }

lemma collectOwnerAvoiding_NOPIVOT(soup : Owner, pivot : Object, rv : set<Object>)
   decreases allAMFOs(soup), 10
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires rv == collectOwnerAvoiding(soup,pivot)

   requires forall seed <- soup :: outside(seed,pivot)
    ensures pivot !in flatten(soup)
    ensures pivot !in rv
    ensures rv == flatten(soup)
{
   assert forall seed <- soup :: outside(seed,pivot);

   assert forall  seed <- soup :: collectObjectOwnerAvoiding(seed,pivot) == seed.AMFO;

}


//
//
// lemma collectOwnerAvoiding_PIVOT(soup : Owner, pivot : Object, rv : set<Object>)
//    decreases allAMFOs(soup), 10
//    requires forall o <- soup :: o.Ready()
//    requires pivot.Ready()
//    requires rv == collectOwnerAvoiding(soup,pivot)
//    requires pivot in flatten(soup)
//     ensures pivot !in flatten(soup)
//     ensures pivot !in rv
//     ensures rv == flatten(soup)
// {
//    assert forall seed <- soup :: outside(seed,pivot);
//
//    assert forall  seed <- soup :: collectObjectOwnerAvoiding(seed,pivot) == seed.AMFO;
//
// }
//
//
//

lemma {:timeLimit 30} MILLION_DOLLAR_DREAM(soup : Owner, pivot : Object, rv : set<Object>)
    //scopes output of cOA between flattern(soup) and (flatten(soup) - pivot.AMFO)
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires rv == collectOwnerAvoiding(soup,pivot)
    ensures forall r <- rv :: r in flatten(soup)
    ensures pivot !in rv
    ensures flatten(soup) >= rv >= (flatten(soup) - pivot.AMFO)
{
  if (soup == {})
      { assert flatten(soup) == {};
        assert collectOwnerAvoiding(soup,pivot) == {};
        assert rv == {};
        assert {} == {} - pivot.AMFO; //nothing shall come from nothing
        assert {} == flatten(soup) - pivot.AMFO;
        assert {} >= rv >= {};
        return;
      }


  forall o : Object <- soup
      ensures o.AMFO >= collectObjectOwnerAvoiding(o,pivot) >= (o.AMFO - pivot.AMFO)
  //vvvvvvvvvvvvvvvvvvv
  //  ensures flatten(soup) >= collectObjectOwnerAvoiding(o,pivot) >= (flatten(soup) - pivot.AMFO)  //breaks
  //^^^^^^^^^^^^^^^^^^^^
     {
      var rr := collectObjectOwnerAvoiding(o,pivot);
      TALLER_THAN_GOD(o,pivot,rr);
      assert o.AMFO >= rr >= (o.AMFO - pivot.AMFO);
      assert flatten(soup) >= rr;
     }

       assert  flatten(soup) >= rv;
       var lowerBound0 := (set seed <- soup, ooo <- (seed.AMFO - pivot.AMFO) :: ooo);
       assert rv >= lowerBound0;
       var lowerBound1 := (set seed <- soup, ooo <- seed.AMFO :: ooo) - (set seed <- soup, ooo <- pivot.AMFO :: ooo);
       SET_COMP_MINUS2(soup,pivot,lowerBound0,lowerBound1);
       assert lowerBound1 == flatten(soup) - pivot.AMFO;
       assert lowerBound1 == lowerBound0;
       assert rv >=  flatten(soup) - pivot.AMFO;
       assert flatten(soup) >= rv >= (flatten(soup) - pivot.AMFO);
}

lemma SOUP_TO_NUTS(soup : Owner, pivot : Object, rv : set<Object>)
    //given collectOwnerAvoiding (WHY? WHY?)oh
   //verifies seed.AMFO >= collectObjectOwnerAvoiding(seed,pivot)
   //verifies 28.10.2026
   decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires rv == collectOwnerAvoiding(soup,pivot)
   requires forall seed <- soup :: seed.AMFO >= collectObjectOwnerAvoiding(seed,pivot)
   requires forall seed <- soup :: collectObjectOwnerAvoiding(seed,pivot) >= (seed.AMFO - pivot.AMFO)
    ensures forall seed <- soup :: seed.AMFO >= collectObjectOwnerAvoiding(seed,pivot) >= (seed.AMFO - pivot.AMFO)

    ensures (set seed <- soup, ooo <- seed.AMFO :: ooo) == flatten(soup)
{}

lemma SET_COMP_MINUS1(soup : Owner, pivot : Object, rv : set<Object>)
  //setcomp soup - set comp pivot === flatten - pivot
   decreases allAMFOs(soup), 3
  //  requires forall o <- soup :: o.Ready()
  //  requires pivot.Ready()
  //verified Oct 29.10.2026
   requires soup > {}
    ensures (set seed <- soup, ooo <-  seed.AMFO :: ooo) == flatten(soup)
    ensures (set seed <- soup, ooo <- pivot.AMFO :: ooo) == pivot.AMFO

   requires rv == (set seed <- soup, ooo <- seed.AMFO :: ooo) - (set seed <- soup, ooo <- pivot.AMFO :: ooo)
    ensures rv == (set seed <- soup, ooo <- seed.AMFO :: ooo) - pivot.AMFO
    ensures rv == flatten(soup)                               - pivot.AMFO
    ensures rv == flatten(soup) - pivot.AMFO
{
    assume forall o <- soup :: o.Ready();
    assume pivot.Ready();
}


lemma {:timeLimit 10} SET_COMP_MINUS2(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
 //converts set comp to subtraction
   decreases allAMFOs(soup), 3
    requires soup > {}
    requires rv0 == (set seed <- soup, ooo <- (seed.AMFO - pivot.AMFO) :: ooo)
    requires rv1 == (flatten(soup) - pivot.AMFO)
  //verified Oct 29.10.2026
   ensures rv0 == rv1
{
    assume forall o <- soup :: o.Ready();
    assume pivot.Ready();

    assert forall seed <- soup, ooo <- (seed.AMFO - pivot.AMFO) :: ooo in rv0;
    assert forall r <- rv0 :: (r in flatten(soup)) && (r !in pivot.AMFO);

    assert forall seed <- soup, ooo <- seed.AMFO | ooo !in pivot.AMFO :: ooo in rv0;
    assert forall ooo <- flatten(soup) | ooo !in pivot.AMFO :: ooo in rv0;

    assert (set ooo <- flatten(soup) | ooo !in pivot.AMFO :: ooo) == rv0;
    assert (flatten(soup) - pivot.AMFO) == rv0;
    assert rv1 == rv0;


    // assert (forall r <- rv0 :: (r in flatten(soup)) && (r !in pivot.AMFO));
    // assert (forall r <- rv0 :: (r in flatten(soup))) && (forall r <- rv0 :: (r !in pivot.AMFO));
    // assert (forall r <- rv0 :: (r in flatten(soup))) && (forall r <- rv0 :: (r !in pivot.AMFO));
//    assert rv0 == ((set r <- flatten(soup) :: r) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r));


//    assert rv0 == flatten(soup) - pivot.AMFO;

}
//
// lemma {:timeLimit 10} SET_COMP_MINUS(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
//    decreases allAMFOs(soup), 3
//     requires soup > {}
//     requires rv0 == (set seed <- soup, ooo <- (seed.AMFO - pivot.AMFO) :: ooo)
//     requires rv1 == (set seed <- soup, ooo <- seed.AMFO :: ooo) - (set seed <- soup, ooo <- pivot.AMFO :: ooo)
//
//    //ensures rv0 == rv1
// {
//     assume forall o <- soup :: o.Ready();
//     assume pivot.Ready();
//
//     assert forall r <- rv0 :: (r in flatten(soup)) && (r !in pivot.AMFO);
//     assert (forall r <- rv0 :: (r in flatten(soup))) && (forall r <- rv0 :: (r !in pivot.AMFO));
// ///    assert rv0 == ((set r <- flatten(soup) :: r) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r));  //breaks
//
//     assert (forall r <- rv1 :: (r in flatten(soup))) && (forall r <- rv1 :: (r !in pivot.AMFO));
//     assert rv1 == ((set r <- flatten(soup) :: r) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r));
//     assert rv1 == flatten(soup) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r);
//     assert rv1 == flatten(soup) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r);
//     assert rv1 == flatten(soup) - pivot.AMFO;
//
//
//     assert (set seed <- soup, ooo <- seed.AMFO :: ooo) == flatten(soup);
//
//     assert rv1 == ((set r <- flatten(soup) :: r) * (set r <- flatten(soup) | (r !in pivot.AMFO) :: r));
//
//     assert forall seed <- soup, ooo <- seed.AMFO :: ooo in flatten(soup);
//     assert forall r <- rv0 :: (exists seed <- soup :: r in (seed.AMFO - pivot.AMFO));
//     assert forall r <- rv0 :: ((exists seed <- soup :: r in (seed.AMFO - pivot.AMFO)) && r !in pivot.AMFO);
//     assert forall r <- rv0 :: ((exists seed <- soup :: r in seed.AMFO) && r !in pivot.AMFO);
//    // assert forall seed <- soup, ooo <- seed.AMFO | ooo !in  pivot.AMFO :: ooo in rv0;   //breaks
//    // assert forall r <- flatten(soup) :: (r !in pivot.AMFO) == (r in rv0);
//
//
// }



lemma MORRISSEY(soup : Owner, pivot : Object, rv : set<Object>)
 //collecting a soup of pivots
 //leaves you with... a pivot
 //verified 28 OCt 2026
   decreases allAMFOs(soup), 3
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires rv == (set seed <- soup, ooo <- pivot.AMFO :: ooo)
    ensures (soup > {}) ==> (rv == pivot.AMFO)
{
//  if (soup == {}) { assert rv == {}; return; }
//
//   assert soup > {};
//
//   assert (set seed <- soup :: seed) == soup;
//   assert (set seed <- soup :: pivot) == {pivot};
//   assert (set seed <- soup :: pivot.AMFO) == {pivot.AMFO};
//   assert (set ooo <- pivot.AMFO :: ooo) == pivot.AMFO;
//
//   assert forall i <- rv :: i in pivot.AMFO;
//   assert forall i <- pivot.AMFO :: i in rv;
//   assert rv == (set seed <- soup, ooo <- pivot.AMFO :: ooo);
//   assert rv == pivot.AMFO;
}


lemma TALLER_THAN_GOD(o : Object, pivot : Object, rv : set<Object>)
 // says collectObjectOwnerAvoiding(o,pivot) is between AMFO and AMF-pivot
 // see also SOUP_TO_NUTS
  //whhy is thos oen so much woprk if SOUP_TO_NUTS does enough?
//VERIFIES 28/10/20267
  decreases o.AMFO, 1
   requires o.Ready()
   requires rv == collectObjectOwnerAvoiding(o,pivot)

    ensures forall r <- rv :: r in o.AMFO
    ensures (o == pivot) ==> (rv == {})
    ensures pivot !in rv

    ensures o.AMFO >= rv
    ensures rv >= (o.AMFO - pivot.AMFO)
    ensures o.AMFO >= rv >= (o.AMFO - pivot.AMFO)

 { assume pivot.Ready();  assume forall r <- rv :: r.Ready();

    if (outside(o,pivot)) { assert rv == o.AMFO; assert rv >= (o.AMFO - pivot.AMFO); return; }

    assert inside(o,pivot);
    if (o == pivot)
         { assert o.AMFO == pivot.AMFO;
           assert o.AMFO -  pivot.AMFO == {};
           assert rv == {};
           assert rv >= (o.AMFO - pivot.AMFO);
           return; }

     assert strictlyInside(o,pivot);

     assert o in rv;
     var rr := collectOwnerAvoiding(o.owner,pivot);
     MILLION_DOLLAR_DREAM(o.owner,pivot,rr);
     assert flatten(o.owner) >= rr >= (flatten(o.owner) - pivot.AMFO);
    // assert o.AMFO >= rr >= (o.AMFO - pivot.AMFO);//breaks??
 }
///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////

function collectStrictlyInside(soup : Owner, pivot : Object) : (rv : set<Object>)
///version from BROWNE
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires forall r <- flatten(soup) :: r.Ready()
    ensures forall r <- rv :: strictlyInside(r,pivot)
    ensures forall r <- rv :: r in flatten(soup)
    ensures forall r <- flatten(soup) :: strictlyInside(r,pivot) ==> (r in rv)
    { var rr := (set o <- soup, ooo <- collectObjectStrictlyInside(o,pivot) :: ooo);

      assert (forall o <- soup :: ((forall r <- o.AMFO :: strictlyInside(r,pivot) ==> (r in collectObjectStrictlyInside(o,pivot)))));
      assert forall o <- soup, ooo <- o.AMFO :: strictlyInside(ooo,pivot) ==> (ooo in rr);
      assert forall o <- soup, ooo <- o.AMFO :: ooo in flatten(soup);
      assert forall r <- flatten(soup) :: r in ((set o <- soup, ooo <- o.AMFO :: ooo) + soup);
      assert forall o <- soup :: o.Ready();
      assert forall o <- soup :: o in o.AMFO;
      assert soup <= (set o <- soup, ooo <- o.AMFO :: ooo);
      // assert (forall r <- flatten(soup) :: r in ((set o1 <- soup, ooo <- o.AMFO :: ooo) + soup))
      //         <==>
      //         (forall r <- flatten(soup) :: r in ((set o <- soup, ooo <- o.AMFO :: ooo)));

      assert (((set o <- soup, ooo <- o.AMFO :: ooo) + soup))
              ==
             (((set o <- soup, ooo <- o.AMFO :: ooo)));

      assert forall     ooo <- flatten(soup) :: strictlyInside(ooo,pivot) ==> (ooo in rr);
      rr
      }


function collectObjectStrictlyInside(o : Object, pivot : Object) : (rv : set<Object>)
///version from BROWNE
  decreases o.AMFO, 1
   requires o.Ready()
    ensures forall r <- rv :: strictlyInside(r,pivot)
    ensures forall r <- rv :: r in o.AMFO
    ensures forall r <- o.AMFO :: strictlyInside(r,pivot) ==> (r in rv)
    ensures rv <= argh(o)
    { if (not(strictlyInside(o,pivot))) then ({}) else ({o}+collectStrictlyInside(o.owner,pivot)) }




lemma {:timeLimit 30} collectStrictlyInside_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flatten(soup0) >= flatten(soup1)
   ensures collectStrictlyInside(soup0,pivot) >= collectStrictlyInside(soup1,pivot)
   {
    assert collectStrictlyInside(soup0,pivot) <= flatten(soup0);
    assert forall x <- collectStrictlyInside(soup0,pivot)  :: strictlyInside(x,pivot);
    assert forall r <- flatten(soup0) :: strictlyInside(r,pivot) ==> (r in collectStrictlyInside(soup0,pivot));
    assert collectStrictlyInside(soup1,pivot) <= flatten(soup1);
    assert forall x <- collectStrictlyInside(soup1,pivot)  :: strictlyInside(x,pivot);
    assert forall r <- flatten(soup1) :: strictlyInside(r,pivot) ==> (r in collectStrictlyInside(soup1,pivot));

    assert collectStrictlyInside(soup0,pivot)    >= collectStrictlyInside(soup1,pivot);
   }






lemma collectOutside_RESULT2(soup : Owner, pivot : Object)
///version from collectSI
  decreases allAMFOs(soup), 5
   requires pivot.Ready()
   requires forall o <- soup :: o.Ready()
//   requires rv == collectOutside(soup,pivot)
    ensures forall r <- collectOutside(soup,pivot) :: outside(r,pivot)
    ensures forall r <- collectOutside(soup,pivot) :: r in flatten(soup)
    ensures forall o <- soup, r <- o.AMFO | outside(r,pivot) :: r in collectOutside(soup,pivot)
    ensures forall r <- flatten(soup) | outside(r,pivot) :: r in collectOutside(soup,pivot)
    ensures allOutside(flatten(soup), pivot) == collectOutside(soup,pivot)
    {
      var rv := (set o <- soup, ooo <- collectObjectOutside(o,pivot) :: ooo);
      assert forall o <- soup :: collectObjectOutside(o,pivot) <= rv;
     forall o <- soup ensures ( forall r <- o.AMFO | outside(r,pivot) :: r in collectObjectOutside(o,pivot) )  { collectObjectOutside_RESULT2(o,pivot); }
//      forall o <- soup ensures ( true)  { collectObjectOutside_RESULT2(o,pivot); }
      assert forall o <- soup, r <- o.AMFO | outside(r,pivot) :: r in collectObjectOutside(o,pivot);
      assert forall o <- soup, r <- o.AMFO | outside(r,pivot) :: r in rv;
      assert (set o <- soup, r <- o.AMFO :: r) == flatten(soup);
      assert forall r <- flatten(soup) | outside(r,pivot) :: r in rv;
      assert allOutside(flatten(soup), pivot) == rv;

      forall o <- soup, ooo <- collectObjectOutside(o,pivot) ensures (true)
        {
   assert forall  r <- o.AMFO | outside(r,pivot) :: r in collectObjectOutside(o,pivot);
    assert outside(ooo,pivot)  <==> (ooo in collectObjectOutside(o,pivot) ) ;

      }
      // (set o <- soup, ooo <- collectObjectOutside(o,pivot) :: ooo) }
    }


lemma collectObjectOutside_RESULT2(o : Object, pivot : Object)
///version from collectSI
  decreases o.AMFO, 3
   requires o.Ready()
   requires pivot.Ready()
    ensures forall r <- collectObjectOutside(o,pivot) :: outside(r,pivot)
    ensures forall r <- collectObjectOutside(o,pivot) :: r in o.AMFO
    ensures collectObjectOutside(o,pivot) <= argh(o)
    ensures forall r <- o.AMFO | outside(r,pivot) :: r in collectObjectOutside(o,pivot)
    { if (not(outside(o,pivot)))
        { collectOutside_RESULT2(o.owner,pivot);
         } else {
        collectOutside_RESULT2(o.owner,pivot);
    }
  }

function collectOutside(soup : Owner, pivot : Object) : (rv : set<Object>)
///all outside owners, mutually recursive...
///version converted from collectStrictlyInside...
  decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
    ensures forall r <- rv :: outside(r,pivot)
    ensures forall r <- rv :: r in flatten(soup)
    // ensures forall o <- (soup), r <- o.AMFO | outside(r,pivot) :: r in rv
    // ensures forall r <- (soup) | outside(r,pivot) :: r in rv
    { assert forall o <- soup :: o.Ready(); assert pivot.Ready();
      (set o <- soup, ooo <- collectObjectOutside(o,pivot) :: ooo) }

function collectObjectOutside(o : Object, pivot : Object) : (rv : set<Object>)
///all outside owners, mutually recursive...
///version converted from collectStrictlyInside...
   decreases o.AMFO, 1
   requires o.Ready()
   requires pivot.Ready()
    ensures forall r <- rv :: outside(r,pivot)
    ensures forall r <- rv :: r in o.AMFO
    ensures rv <= argh(o)
   //  ensures forall r <- o.AMFO | outside(r,pivot) :: r in rv
    { if (not(outside(o,pivot))) then (collectOutside(o.owner,pivot)) else ({o}+collectOutside(o.owner,pivot)) }


///////// //////////// ///////// //////////// ///////// //////////// ///////// ////////////


function flownerOwnerAvoidingAlt(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); ownerAvoidingAlt(o,pivot,owner) :: owner}


function flownerOutsideAvoidingAlt(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); outsideAvoidingAlt(o,pivot,owner) :: owner}


function flownerOutsideAvoiding(soup : OWNR, pivot : Object)  : (rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
 {set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); outsideAvoiding(o,pivot,owner) :: owner}

function flownerOwnerTroll(soup : OWNR, pivot : Object)  : (rv : Owner)
  //requires AllReady(flatten(soup)) && pivot.Ready()
 {assume AllReady(flatten(soup)) && pivot.Ready();
  set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); fromPartToWholeWithoutTheTroll(o,owner,pivot) :: owner}

function flownerOutsideTroll(soup : OWNR, pivot : Object)  : (rv : Owner)
  //requires AllReady(flatten(soup)) && pivot.Ready()
 {assume AllReady(flatten(soup)) && pivot.Ready();
  set o <- soup, owner <- o.AMFO | PART_INSIDE_OWNER(soup,pivot); fromPartToWholeWithoutTheTroll(o,owner,pivot) && outside(owner,pivot) :: owner}


predicate hackOwnerOutsideAvoiding(o : Object, pivot : Object, owner : Object)  : (rv : bool)
  decreases o.AMFO, 2
   requires o.Ready() && pivot.Ready() && owner.Ready()  requires inside(o, owner)  reads {}
    ensures rv ==> outside(owner,pivot)
      { owner in collectObjectOutsideAvoiding(o,pivot) }


lemma FUCKOTONIC(soup0 : Owner, soup1 : Owner, pivot : Object)
//I'm pretty fucking sure that XX avoiding anytihng avross the soup
//*isn't* monotiic, or fucktonic or any such thing.
//so this sholdh't verify and indeed it does not
//
//30Oct2026 - why?- why why?  so long as you *dont* rely
// on particualr parameters of actual objects **in the soup**
// but only on whether objects are inside the pivot or not
// i.e. you're *not* conditioning things on the "seed" argument of ownerX/3 predicates
//arent we going to be OK?
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flatten(soup0) >= flatten(soup1)
///  ensures flownerOutsideAvoiding(soup0,pivot)  >= flownerOutsideAvoiding(soup1,pivot)
{
  assert soup1 <= flatten(soup1);
  assert soup1 <= flatten(soup0);
  assert forall s1 <- soup1 :: exists s0 <- soup0 :: s1 in s0.AMFO;
}

lemma DOWNWARDS_DOGE(down : Object, seed : Object, pivot : Object)
 decreases down.AMFO, 10
  requires down.Ready() && seed.Ready() && pivot.Ready()
  requires inside(down,seed)
  requires down != pivot //(I think I ned this or it all stops)
  requires outside(down,pivot)  //ths is overkill but should be enough!   /fuyck yeah
    //or does ot een fuckiong matter????
   ensures collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot)
  {
    if (down == seed) { return; }

    if (seed == pivot)
      {
        assert collectObjectOutsideAvoiding(seed,pivot) == {};
        assert collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot);
        return;
      }

    if (outside(seed,pivot))
      {
        assert collectObjectOutsideAvoiding(seed,pivot) == seed.AMFO;
        if (outside(down,pivot))
          {
            assert collectObjectOutsideAvoiding(down,pivot) == down.AMFO;
            assert strictlyInside(down,seed);
            assert collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot);
            return;
           }

        assert inside(down,pivot);
          assert down != pivot;
          assert inside(down,seed);
          assert down != seed;
          assert exists do <- down.owner :: inside(do,seed);
          assert collectObjectOutsideAvoiding(down,pivot) == collectOutsideAvoiding(down.owner,pivot);
    assert inside(down,seed);
    assert exists do <- down.owner :: inside(do,seed);
    var do :| do in down.owner && inside(do,seed);  // can do = pivot??
     assert pivot !in seed.AMFO;
     assert do != pivot;
     assert inside(do,seed);
    DOWNWARDS_DOGE(do,seed,pivot);// by {  reveal CUNT; assert down != pivot; assert inside(down,seed); }
    assert collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot);

         return;
      }

    assert strictlyInside(down,pivot);
    assert collectObjectOutsideAvoiding(down,pivot) == collectOutsideAvoiding(down.owner,pivot);

    assert inside(down,seed);
    assert exists do <- down.owner :: inside(do,seed);
    var do :| do in down.owner && inside(do,seed);
     assert do != pivot;
     assert inside(do, seed);
    DOWNWARDS_DOGE(do,seed,pivot);
    assert collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot);
  }


lemma DOWNWARDS_ELON(down : Object, seed : Object, pivot : Object)
 decreases down.AMFO, 1
  requires down.Ready() && seed.Ready() && pivot.Ready()
  requires inside(down,seed)
  requires down != pivot //(I think I ned this or it all stops)
  requires down != seed //(options see above)
  requires outside(down,pivot)
  requires collectObjectOutsideAvoiding(down,pivot) == collectOutsideAvoiding(down.owner,pivot)
   ensures collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot)
{
    assert inside(down,seed);
    assert exists do <- down.owner :: inside(do,seed);
    var do :| do in down.owner && inside(do,seed);
     assert CUNT: do != pivot;
     assert inside(do,seed);
    DOWNWARDS_DOGE(do,seed,pivot) by {  reveal CUNT; assert do != pivot; assert inside(do,seed); }
    assert collectObjectOutsideAvoiding(down,pivot) >= collectObjectOutsideAvoiding(seed,pivot);
}


// lemma DOWNWARDS_MUSK(soup0 : Owner, soup1 : Owner, pivot : Object)
//  decreases allAMFOs(soup1)
//   requires forall s <- soup0 :: s.Ready()
//   requires forall s <- soup1 :: s.Ready()
//   requires pivot.Ready()
//   requires flatten(soup0) >= flatten(soup1)
//   requires pivot !in soup0
//   requires pivot !in soup1
// //  requires inside(down,seed)
// //  requires down != pivot //(I think I ned this or it all stops)
// //  requires down != seed //(options see above)
// //  requires outside(down,pivot)
//    ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
//    {
// //UNFINIEHED.  BE NICE TO HAVE THOUGHm, RIGHT??
// //see HEBDEN_BRIDGE
//    }


     //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
    //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
  //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
 //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //
//   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //   //





//
// predicate recOwnerOutsideAvoiding(o : Object, pivot : Object, owner : Object)  : (rv : bool)
//   decreases o.AMFO, 1
//    requires o.Ready() && pivot.Ready() && owner.Ready()  requires inside(o, owner)  reads {}
//     ensures rv ==> outside(owner,pivot)
//     {  && outside(owner,pivot)
//        &&
//       if (outside(o,pivot)) then (o.AMFO)
//         else if (o == pivot) then ({})
//           else (collectOutsideAvoiding(o.owner,pivot)) }


lemma DUMBO(o : Object, pivot : Object)
  decreases o.AMFO, 1
   requires o.Ready() && pivot.Ready()
   requires outside(o,pivot)
    ensures forall oo <- o.AMFO :: outside(oo,pivot)
    {}




function arghStrictlyInside(o : Object, pivot : Object) : Owner
  decreases o.AMFO
   requires o.Ready()
 { allStrictlyInside(argh(o), pivot) }


//
// function collectObjectStrictlyInside(o : Object, pivot : Object) : (rv : set<Object>)
//   decreases o.AMFO, 10
// //   requires o.Ready()
//    ensures rv <= o.AMFO
//     { assume o.Ready(); if (not(strictlyInside(o,pivot))) then ({}) else ({o}+collectStrictlyInside(o.owner,pivot)) }
//
//
// function collectStrictlyInside(soup : Owner, pivot : Object) : (rv : set<Object>)
//   // requires forall o <- soup :: o.Ready()
//       decreases allAMFOs(soup), 20
//         ensures rv <= flatten(soup)
//     { assume forall o <- soup :: o.Ready(); (set o <- soup, ooo <- collectObjectStrictlyInside(o,pivot) :: ooo) }
//




///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// RESULT lemmas that expand on the results of the flowner functions
////
////


lemma {:timeLimit 30} collectStrictlyInside_RESULT(soup : Owner, pivot : Object, rv : Owner)
 decreases allAMFOs(soup)
  requires AllReady(flatten(soup)) && pivot.Ready() && AllReady(flatten(rv))
  requires collectStrictlyInside(soup,pivot) == rv
   ensures forall r <- rv :: r in flatten(soup)
  // ensures rv <= collectOwnerAvoiding(soup,pivot)
  ensures forall r <- rv :: strictlyInside(r,pivot)
  ensures forall r <- flatten(soup) | strictlyInside(r,pivot) :: r in rv
  //  ensures forall owner <- rv :: exists o <- soup | owner in o.AMFO ::
  //         (PART_INSIDE_OWNER(soup,pivot);  ownerStrictlyInside(o,pivot,owner))
{
  if (soup == {}) {return;}

  forall oo <- soup ensures (true) {
    var rs := collectObjectStrictlyInside(oo, pivot);
    assert (oo in rs) ==> strictlyInside(oo,pivot);
    collectStrictlyInside_RESULT(oo.owner,pivot, collectStrictlyInside(oo.owner,pivot) );
  // assert rs == if (strictlyInside(oo,pivot)) then {oo} + collectStrictlyInside(oo.owner, pivot) else {};
   assert forall r <- rs :: strictlyInside(r,pivot);
    assert rs <= flatten(soup);
  }
}

lemma CREWE(soup : Owner, pivot : Object)
  decreases allAMFOs(soup)
   requires AllReady(flatten(soup)) && pivot.Ready()
    ensures collectStrictlyInside(soup,pivot) <= collectOwnerAvoiding(soup,pivot)
  {
   if (soup == {}) { return; }

    forall o <- soup
       ensures (collectObjectStrictlyInside(o,pivot) <= collectObjectOwnerAvoiding(o,pivot) )
        {
            NANTWICH(o,pivot);
        }
    }

lemma NANTWICH(o : Object, pivot : Object)
  decreases o.AMFO
   requires o.Ready() && pivot.Ready()
    ensures collectObjectStrictlyInside(o,pivot) <= collectObjectOwnerAvoiding(o,pivot)
  {

var internalCollectObjectOwnerAvoiding :=
     if (outside(o,pivot)) then (o.AMFO)
        else if (o == pivot) then ({})
          else ({o}+collectOwnerAvoiding(o.owner,pivot));

assert not(strictlyInside(o,pivot)) <==>   ((outside(o,pivot)) || (o == pivot));

var internalCollectObjectStrictlyInside :=
   if (not(strictlyInside(o,pivot))) then ({}) else ({o}+collectStrictlyInside(o.owner,pivot));

assert internalCollectObjectStrictlyInside ==
 if (outside(o,pivot) || (o == pivot)) then ({}) else ({o}+collectStrictlyInside(o.owner,pivot));
  }



lemma flownerOnly_collectBeyond_RESULT(soup : Owner, pivot : Object, rv : Owner)
//verified 23Sep2026 - compare ONLY_PIVOT
  requires AllReady(flatten(soup)) && pivot.Ready() && AllReady(flatten(rv))
  requires flownerOnlyPivot(soup,pivot) == rv
   ensures (pivot  in flownerAll(soup))  ==> (rv == pivot.AMFO)
   ensures (pivot !in flownerAll(soup)) ==> (rv == {})
   ensures (pivot  in flatten(soup))  ==> (rv == pivot.AMFO)
   ensures (pivot !in flatten(soup)) ==> (rv == {})
   ensures rv == (if (pivot in flatten(soup)) then (pivot.AMFO) else {})
   ensures collectBeyondPivot(soup, pivot) == rv
   {
   assert rv == flownerOnlyPivot(soup, pivot);
FLOWNER_SHORTCUT_OnlyBeyond(soup, pivot, rv);
   assert rv == collectBeyondPivot(soup, pivot);
 LEMMA_collectBeyondPivot1(soup, pivot, rv);
   }



lemma flownerStrictlyOutside_RESULT(soup : Owner, pivot : Object, rv : Owner)
 //verfies!!!
  requires AllReady(flatten(soup)) && pivot.Ready() && AllReady(flatten(rv))
  requires flownerStrictlyOutside(soup,pivot) == rv
   ensures forall owner <- rv :: exists o <- soup | owner in o.AMFO ::
          (PART_INSIDE_OWNER(soup,pivot);  ownerStrictlyOutside(o,pivot,owner))
{}



lemma flownerStrictlyInside_RESULT(soup : Owner, pivot : Object, rv : Owner)
 //verfies!!!  -- coould tweak to take a split I guess
  requires AllReady(flatten(soup)) && pivot.Ready() && AllReady(flatten(rv))
  requires flownerStrictlyInside(soup,pivot) == rv
   ensures forall r <- flatten(soup) | strictlyInside(r,pivot) :: r in rv
   ensures forall r <- rv :: r in flatten(soup)
   ensures forall r <- rv :: strictlyInside(r,pivot)
   ensures forall owner <- rv :: exists o <- soup | owner in o.AMFO ::
          (PART_INSIDE_OWNER(soup,pivot);  ownerStrictlyInside(o,pivot,owner))
{}





///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// MONOTONIC lemmas about on the results of the flowner functions
////
////

lemma flownerAll_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
 //given the input is stupidlyHappy (close to flatten(soup0) >= close to(soup1)
 //then all the "partials" are at MONOTNOIC
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()

 requires stupidlyHappy(soup0, soup1, pivot)

  requires flownerAll(soup0) >= flownerAll(soup1)
  requires flatten(soup0) >= flatten(soup1)

   ensures flownerStrictlyInside(soup0,pivot)    >= flownerStrictlyInside(soup1,pivot)
   ensures flownerOnlyPivot(soup0,pivot)         >= flownerOnlyPivot(soup1,pivot)
   ensures flownerExceptPivot(soup0,pivot)       >= flownerExceptPivot(soup1,pivot)
   ensures flownerOutsidePivot(soup0,pivot)      >= flownerOutsidePivot(soup1,pivot)
   ensures flownerEverythingOutside(soup0,pivot) >= flownerEverythingOutside(soup1,pivot)
   ensures flownerPivotlyOutside(soup0,pivot)    >= flownerPivotlyOutside(soup1,pivot)

  // ensures flownerStrictlyOutside(soup0,pivot)   >= flownerStrictlyOutside(soup1,pivot)
//   ensures flownerOutsideAvoiding(soup0,pivot) >= flownerOutsideAvoiding(soup1,pivot)
//   ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
 //  ensures flownerDisjunctPivot(soup0,pivot)     >= flownerDisjunctPivot(soup1,pivot)
{
    flownerStrictlyInside_MONOTONIC(soup0, soup1, pivot);
    flownerOnlyPivot_MONOTONIC(soup0, soup1, pivot);
    flownerExceptPivot_MONOTONIC(soup0, soup1, pivot);
    flownerOutsidePivot_MONOTONIC(soup0, soup1, pivot);
  //  flownerPivotlyOutside_MONOTONIC(soup0, soup1, pivot);
 //   flownerOutsideAvoiding_MONOTONIC(soup0, soup1, pivot);
}


// {:verify false}
// lemma {:verify false} flownerAll_NOEXCEPT(soup0 : OWNR, soup1 : OWNR, pivot : Object)
//  //without requireing that the input is stupidlyHappy (close to flatten(soup0) >= close to(soup1)
//  //thus NOT supporting the various flownerExceptPivot & flownerOutsidePivot "partials"
//  //then all the *other* "partials" are at MONOTONOIC
//   requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
//
//   requires flownerAll(soup0) >= flownerAll(soup1)
//   requires flatten(soup0) >= flatten(soup1)
//
//    ensures flownerStrictlyInside(soup0,pivot)    >= flownerStrictlyInside(soup1,pivot)
//    ensures flownerOnlyPivot(soup0,pivot)         >= flownerOnlyPivot(soup1,pivot)
// //   ensures flownerEverythingOutside(soup0,pivot) >= flownerEverythingOutside(soup1,pivot)
//    ensures flownerPivotlyOutside(soup0,pivot)    >= flownerPivotlyOutside(soup1,pivot)
//
//   ensures collectOutsideAvoiding(soup0,pivot)    >= collectOutsideAvoiding(soup1,pivot)
// //   ensures flownerExceptPivot(soup0,pivot)       >= flownerExceptPivot(soup1,pivot)
// //   ensures flownerOutsidePivot(soup0,pivot)      >= flownerOutsidePivot(soup1,pivot)
//     ensures flownerOutsideAvoiding(soup0,pivot) >= flownerOutsideAvoiding(soup1,pivot)
// //   ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
//  //  ensures flownerDisjunctPivot(soup0,pivot)     >= flownerDisjunctPivot(soup1,pivot)
// {
//     flownerStrictlyInside_MONOTONIC(soup0, soup1, pivot);
//     flownerOnlyPivot_MONOTONIC(soup0, soup1, pivot);
// }



lemma flownerAll_SONOMONIC(xo : Owner, xo_sp : FlownerSplit, xb : Owner, xb_sp : FlownerSplit, pivot : Object)
  requires AllReady(flatten(xo))
  requires AllReady(flatten(xb))
  requires pivot.Ready()
  requires flownerSplitOK(xo,pivot,xo_sp)
  requires flownerSplitOK(xb,pivot,xb_sp)
  requires true  //wjztaever upi wanmt tp wrote  <== obviously too tired to continue

  requires (xb_sp.fSin >= xb_sp.fSin)
  requires (xb_sp.fOut >= xb_sp.fOut)
  requires (xb_sp.fPvt >= xb_sp.fPvt)

   ensures (xb_sp.fAll >= xb_sp.fAll)
//   ensures stupidlyHappy(xo, xb, pivot)
{
  UNPACK_flownerSplitOK(xo,pivot,xo_sp);
  UNPACK_flownerSplitOK(xb,pivot,xb_sp);
}


lemma flownerAll_SONOMONIC_AND_HAPPY_AND_BOUNDS(xo : Owner, xo_sp : (FlownerSplit), xb : Owner, xb_sp : FlownerSplit, pivot : Object)
  requires AllReady(flatten(xo))
  requires AllReady(flatten(xb))
  requires pivot.Ready()
  requires (forall r <- xb | outside(r,pivot) :: exists s <- xo :: outside(s,pivot) && inside(s,r))
  requires (forall o <- xo :: flatten(o.ownerBound()) >= flatten(xb))

  requires flownerSplitOK(xo,pivot,xo_sp)
  requires flownerSplitOK(xb,pivot,xb_sp)
  requires true  //wjztaever upi wanmt tp wrote  <== obviously too tired to continue

  requires (xo_sp.fSin >= xb_sp.fSin)
  requires (xo_sp.fOut >= xb_sp.fOut)
  requires (xo_sp.fPvt >= xb_sp.fPvt)

   ensures (xo_sp.fAll >= xb_sp.fAll)
   ensures stupidlyHappy(xo, xb, pivot)
{
  UNPACK_flownerSplitOK(xo,pivot,xo_sp);
  UNPACK_flownerSplitOK(xb,pivot,xb_sp);
  assert (forall r <- xb | outside(r,pivot) :: exists s <- xo :: outside(s,pivot) && inside(s,r));
  assert (xo_sp.fAll >= xb_sp.fAll);
  assert (flatten(xo) >= flatten(xb));

  assert stupidlyHappy(xo, xb, pivot);
  assert boundsOK(xo, xb);

}



lemma flownerPivotlyOutside_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
 //verifié 24Sept2026
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flownerAll(soup0) >= flownerAll(soup1)

   ensures flownerPivotlyOutside(soup0,pivot)    >= flownerPivotlyOutside(soup1,pivot)
{
 assert flownerPivotlyOutside(soup0,pivot)
   == (set o <- soup0, owner <- o.AMFO | PART_INSIDE_OWNER(soup0,pivot); ownerPivotlyOutside(o,pivot,owner) :: owner);
 assert flownerPivotlyOutside(soup0,pivot)
   == (set o <- soup0, owner <- o.AMFO | PART_INSIDE_OWNER(soup0,pivot); pivotlyOutside(owner,pivot) :: owner);
 assert flownerPivotlyOutside(soup0,pivot)
   == (set owner <- flownerAll(soup0) | PART_INSIDE_OWNER(soup0,pivot); pivotlyOutside(owner,pivot) :: owner);
 assert flownerPivotlyOutside(soup1,pivot)
   == (set o <- soup1, owner <- o.AMFO | PART_INSIDE_OWNER(soup1,pivot); ownerPivotlyOutside(o,pivot,owner) :: owner);
 assert flownerPivotlyOutside(soup1,pivot)
   == (set o <- soup1, owner <- o.AMFO | PART_INSIDE_OWNER(soup1,pivot); pivotlyOutside(owner,pivot) :: owner);
 assert flownerPivotlyOutside(soup1,pivot)
   == (set owner <- flownerAll(soup1) | PART_INSIDE_OWNER(soup1,pivot); pivotlyOutside(owner,pivot) :: owner);
 assert flownerAll(soup0) >= flownerAll(soup1);
 assert (set owner <- flownerAll(soup0) | PART_INSIDE_OWNER(soup0,pivot); pivotlyOutside(owner,pivot) :: owner)
     >= (set owner <- flownerAll(soup1) | PART_INSIDE_OWNER(soup1,pivot); pivotlyOutside(owner,pivot) :: owner);
 assert flownerPivotlyOutside(soup0,pivot)    >= flownerPivotlyOutside(soup1,pivot);
}



lemma {:timeLimit 30} flownerStrictlyInside_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
 //why is this here.  didn't have a body :-(
 //verifié 24Sept2026
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flownerAll(soup0) >= flownerAll(soup1)
   ensures flownerStrictlyInside(soup0,pivot)    >= flownerStrictlyInside(soup1,pivot)
   {
    flownerPivotlyOutside_MONOTONIC(soup0,soup1,pivot);
    assert flownerPivotlyOutside(soup0,pivot)    >= flownerPivotlyOutside(soup1,pivot);

    FLOWNER_ALL_ALL(soup0, pivot);
    assert flownerStrictlyInside(soup0,pivot) == flownerAll(soup0) - flownerPivotlyOutside(soup0,pivot);
    FLOWNER_ALL_ALL(soup1, pivot);
    assert flownerStrictlyInside(soup1,pivot) == flownerAll(soup1) - flownerPivotlyOutside(soup1,pivot);

    assert flownerStrictlyInside(soup0,pivot)    >= flownerStrictlyInside(soup1,pivot);
   }


lemma {:timeLimit 120}  flownerExceptPivot_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
////verified 25Sep2026
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flatten(soup0) >= flatten(soup1)
//requires flownerAll(soup0) >= flownerAll(soup1)
  requires stupidlyHappy(soup0,soup1,pivot)

   ensures flownerExceptPivot(soup0,pivot)  >= flownerExceptPivot(soup1,pivot)
{
  var rv0 := flownerExceptPivot(soup0,pivot);
  var rv1 := flownerExceptPivot(soup1,pivot);
  assert  flownerAll(soup0) >= flownerAll(soup1);
  assert rv0 == (set o <- soup0, owner <- o.AMFO | PART_INSIDE_OWNER(soup0,pivot); ownerExceptPivot(o,pivot,owner) :: owner);
  assert rv1 == (set o <- soup1, owner <- o.AMFO | PART_INSIDE_OWNER(soup1,pivot); ownerExceptPivot(o,pivot,owner) :: owner);
  assert rv0 >= rv1;
  assert flownerExceptPivot(soup0,pivot)     >= flownerExceptPivot(soup1,pivot);
}



lemma flownerOnlyPivot_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
////verified 23Sep2026
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flownerAll(soup0) >= flownerAll(soup1)
   ensures flownerOnlyPivot(soup0,pivot)  >= flownerOnlyPivot(soup1,pivot)
{
  var rv0 := flownerOnlyPivot(soup0,pivot);
  flownerOnly_collectBeyond_RESULT(soup0,pivot,rv0);
  var rv1 := flownerOnlyPivot(soup1,pivot);
  flownerOnly_collectBeyond_RESULT(soup1,pivot,rv1);
  assert flownerOnlyPivot(soup0,pivot)     >= flownerOnlyPivot(soup1,pivot);
}


lemma flownerOutsidePivot_MONOTONIC(soup0 : OWNR, soup1 : OWNR, pivot : Object)
//feelin' proovie!
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flownerAll(soup0) >= flownerAll(soup1)

  requires stupidlyHappy(soup0,soup1,pivot)

   ensures flownerOutsidePivot(soup0,pivot)  >= flownerOutsidePivot(soup1,pivot)
   ensures flownerOutside(soup0,pivot) >= flownerOutside(soup1,pivot)
{
  var rv0 := flownerOutsidePivot(soup0,pivot);
  var rv1 := flownerOutsidePivot(soup1,pivot);
  var op0 := flownerOnlyPivot(soup0,pivot);
  var op1 := flownerOnlyPivot(soup1,pivot);
  var ep0 := flownerExceptPivot(soup0,pivot);
  var ep1 := flownerExceptPivot(soup1,pivot);

  flownerOnlyPivot_MONOTONIC(soup0,soup1,pivot);
  flownerExceptPivot_MONOTONIC(soup0,soup1,pivot);
  FLOWNER_CONJOINT(soup0,pivot,rv0,op0,ep0);
  FLOWNER_CONJOINT(soup1,pivot,rv1,op1,ep1);
  assert rv0 >= rv1;
  assert flownerOutsidePivot(soup0,pivot)     >= flownerOutsidePivot(soup1,pivot);
}



///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// "shortcut" defintions & lemmas
////  basically recursive alternatives?
////




lemma FUK_DA_POLICE(x : Object, pivot : Object)
  requires pivotlyOutside(x,pivot)
  requires x != pivot
   ensures outside(x,pivot)
{
  assert pivotlyOutside(x,pivot);
  assert not(strictlyInside(x,pivot));
  STRICTLY_COME_INSIDE(x,pivot);
  assert outside(x,pivot) || (x == pivot);
  assert outside(x,pivot);
}





function collectBeyondPivot(soup : OWNR, pivot : Object) : (rv : Owner)
  ensures forall p <- pivot.AMFO :: inside(pivot, p)
  ensures forall r <- rv :: inside(pivot, r)
  ensures (rv == {}) != (rv == pivot.AMFO)
  ensures (forall s <- soup :: outside(s,pivot)) ==> (rv == {})
  ensures (exists s <- soup ::  inside(s,pivot)) ==> (rv == pivot.AMFO)
  ensures forall r <- rv :: inside(pivot, r)
  ensures forall r <- rv :: exists s <- soup :: onlyPivot(s, pivot, r)
  ensures forall r <- rv :: r.Ready()
  ensures (exists s <- soup :: inside(s,pivot)) <==> (pivot in rv)
  { assume forall s <- soup :: s.Ready(); assume pivot.Ready();
    if (exists s <- soup :: inside(s,pivot)) then (pivot.AMFO) else {} }


lemma LEMMA_collectBeyondPivot0(soup : OWNR, pivot : Object, rv : Owner)
  requires forall s <- soup :: s.Ready()
  requires pivot.Ready()
  requires (rv == collectBeyondPivot(soup, pivot))

   ensures forall r <- rv :: inside(pivot, r)
   ensures forall r <- rv :: exists s <- soup :: inside(s,r)
   ensures forall r <- rv :: inside(pivot, r) && (exists s <- soup :: inside(s,r))
   ensures forall r <- rv :: exists s <- soup :: onlyPivot(s,pivot,r)
{}

lemma LEMMA_collectBeyondPivot1(soup : OWNR, pivot : Object, rv : Owner)
  requires forall s <- soup :: s.Ready()
  requires pivot.Ready()
  requires (rv == collectBeyondPivot(soup, pivot))
   ensures (forall s <- soup :: outside(s,pivot)) ==> (rv == {})
   ensures (exists s <- soup ::  inside(s,pivot)) ==> (rv >  {})
   ensures (exists s <- soup ::  inside(s,pivot)) ==> (rv == pivot.AMFO)
{}




lemma GOOLE(o : Object, pivot : Object)
 //all owners past the pivot + all ownres beoynd piviot == all my flattened owners (AMFO) / flat
  requires o.Ready() && pivot.Ready()

   ensures collectBeyondPivot({o},pivot) <= o.AMFO
   ensures collectObjectOutsideAvoiding(o,pivot) <= o.AMFO
   ensures collectObjectOwnerAvoiding(o,pivot) <= o.AMFO
   ensures collectObjectStrictlyInside(o,pivot) <= o.AMFO

    ensures (collectBeyondPivot({o},pivot) + collectObjectOwnerAvoiding(o,pivot)) <= o.AMFO
    ensures (collectBeyondPivot({o},pivot) + collectObjectOwnerAvoiding(o,pivot)) >= o.AMFO
    ensures (collectBeyondPivot({o},pivot) + collectObjectOwnerAvoiding(o,pivot)) == o.AMFO
{
  if (o.owner == {})  { return; }

  assert o.owner > {};

  if (outside(o,pivot))  { return; }

  assert  (inside(o,pivot));

  assert {o} > {};
  assert (exists s <- {o} :: inside(s,pivot));
  assert collectBeyondPivot({o},pivot) == pivot.AMFO;

  var cooa := collectObjectOwnerAvoiding(o,pivot);
  TALLER_THAN_GOD(o, pivot, cooa);

assert  o.AMFO >= cooa >= (o.AMFO - pivot.AMFO);
assert  o.AMFO >= collectObjectOwnerAvoiding(o,pivot) >= (o.AMFO - pivot.AMFO);

assert  (o.AMFO + pivot.AMFO)  >= (collectObjectOwnerAvoiding(o,pivot) + pivot.AMFO) >= ((o.AMFO - pivot.AMFO) + pivot.AMFO);

  SetPlusSubset(o.AMFO, pivot.AMFO);
  assert o.AMFO + pivot.AMFO == o.AMFO;
  SetMinus1Plus1(o.AMFO,pivot.AMFO);
  assert ((o.AMFO - pivot.AMFO) + pivot.AMFO) == o.AMFO;

  assert  o.AMFO  >= (collectObjectOwnerAvoiding(o,pivot) + pivot.AMFO) >= o.AMFO;

  assert  (collectObjectOwnerAvoiding(o,pivot) + collectBeyondPivot({o},pivot)) == o.AMFO;
  SetComm3(collectObjectOwnerAvoiding(o,pivot),collectBeyondPivot({o},pivot),o.AMFO);
  assert  (collectBeyondPivot({o},pivot) + collectObjectOwnerAvoiding(o,pivot)) == o.AMFO;

}

lemma SetComm3<T>(a : set<T>, b: set<T>, c : set<T>)
  requires a + b == c
   ensures b + a == c
{}



lemma {:verify false} {:timeLimit 30} HULLnew(soup : OWNR, pivot : Object)
//
// use HULLold instead? --- this one doens't work *(yet)*
//
//long and chonky version:
//should have a much nicer (and caseless) version by just calling GOOLE
decreases allAMFOs(soup), 1000
  requires AllReady(flatten(soup)) && pivot.Ready()

  //  ensures collectBeyondPivot(soup,pivot) <= flatten(soup)
  //  ensures collectOutsideAvoiding(soup,pivot) <= flatten(soup)
  //  ensures collectOwnerAvoiding(soup,pivot) <= flatten(soup)
  //  ensures collectStrictlyInside(soup,pivot) <= flatten(soup)

     ensures (collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot)) == flatten(soup)
{
    forall seed <- soup ensures ((collectBeyondPivot({seed},pivot) + collectObjectOwnerAvoiding(seed,pivot)) == seed.AMFO)
     {
      GOOLE(seed,pivot);
     }


    forall seed <- soup ensures ((set ooo <- collectBeyondPivot({seed},pivot) :: ooo) == (set ooo <- flattenOnlyPivot({seed},pivot) :: ooo))
      {
       assume AllReady(flatten({seed})) && pivot.Ready();
       FUCK_YOU_TORY_CUNT({seed},pivot);
      }


//    assert (set seed <- soup, ooo <- flattenOnlyPivot({seed},pivot) :: ooo) == flattenOnlyPivot(soup,pivot);

//     var rv1 := collectOwnerAvoiding(soup,pivot);
//     var rv0 := (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo);
//     RORY_TORY(soup,pivot,rv0,rv1);
//     assert rv0 == rv1;
//     assert (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo) == collectOwnerAvoiding(soup,pivot);
//



    assert (set seed <- soup, ooo <- seed.AMFO :: ooo) == flatten(soup);

    // assert (set seed <- soup, ooo <- collectBeyondPivot({seed},pivot) :: ooo) <= collectBeyondPivot(soup,pivot);
    // assert (set seed <- soup, ooo <- collectBeyondPivot({seed},pivot) :: ooo) >= collectBeyondPivot(soup,pivot);

//    assert (set seed <- soup, ooo <- collectObjectOwnerAvoiding(seed,pivot) :: ooo) >= collectOwnerAvoiding(soup,pivot);
    assert (set seed <- soup, ooo <- collectObjectOwnerAvoiding(seed,pivot) :: ooo) <= collectOwnerAvoiding(soup,pivot);
//   SetLtGtEq( (set seed <- soup, ooo <- collectObjectOwnerAvoiding(seed,pivot) :: ooo) , collectOwnerAvoiding(soup,pivot) );
    assert (set seed <- soup, ooo <- collectObjectOwnerAvoiding(seed,pivot) :: ooo) == collectOwnerAvoiding(soup,pivot);


  //  assert (collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot)) == flatten(soup);
}



lemma SELBY0(soup : Owner, x : Object, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
   requires exists seed <- soup :: x in collectObjectOutsideAvoiding(seed,pivot)
    ensures x in collectOutsideAvoiding(soup,pivot)
{}


lemma SELBY1(soup : Owner, x : Object, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
   requires x in collectOutsideAvoiding(soup,pivot)
    ensures exists seed <- soup :: x in collectObjectOutsideAvoiding(seed,pivot)
{}


lemma SELBY2(soup : Owner, x : Object, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
   requires x in collectOutsideAvoiding(soup,pivot)
    ensures x in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo)
{
  SELBY1(soup,x,pivot);
}


lemma SELBY3(soup : Owner, x : Object, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
   requires exists seed <- soup :: x in collectObjectOutsideAvoiding(seed,pivot)
    ensures x in collectOutsideAvoiding(soup,pivot)
 {}


lemma SELBY4(soup : Owner, x : Object, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
//   requires x in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo)
   requires exists seed <- soup :: x in collectObjectOutsideAvoiding(seed,pivot)
    ensures x in collectOutsideAvoiding(soup,pivot)
{
  SELBY3(soup,x,pivot);
}


lemma SELBY(soup : Owner, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()

  ensures collectOutsideAvoiding(soup,pivot) >= set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo
//  ensures collectOutsideAvoiding(soup,pivot) <= set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo
 // ensures collectOutsideAvoiding(soup,pivot) == set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo
{
     assert forall x <-  collectOutsideAvoiding(soup,pivot) ::  exists seed <- soup :: x in collectObjectOutsideAvoiding(seed,pivot);

     assert forall x <-  collectOutsideAvoiding(soup,pivot) ::  exists seed <- soup :: x in (set ooo <- collectObjectOutsideAvoiding(seed,pivot));

     forall x <-  collectOutsideAvoiding(soup,pivot) ensures (x in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo)) {
        SELBY2(soup,x,pivot);
     }

     forall seed <- soup, x <- collectObjectOutsideAvoiding(seed,pivot)
        ensures x in collectOutsideAvoiding(soup,pivot)
        {
        assert x in collectObjectOutsideAvoiding(seed,pivot);
        assert x in (set ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo);
        SELBY4(soup,x,pivot);
        }

    //  forall x <- (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo)
    //     ensures x in collectOutsideAvoiding(soup,pivot)
    //     {
    //     assert x in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo);
    //     assert x in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) :: ooo);
    //     SELBY4(soup,x,pivot);
    //     }

//     assert forall x <-  collectOutsideAvoiding(soup,pivot) :: x in  (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) ::ooo);
//     assert forall seed <- soup, x <- collectObjectOutsideAvoiding(seed,pivot) :: x in  collectOutsideAvoiding(soup,pivot);

//     assert forall x <-  (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,pivot) ::ooo) :: x in  collectOutsideAvoiding(soup,pivot);
}

































lemma HULL(soup : OWNR, pivot : Object)
//long and chonky version:
//should have a much nicer (and caseless) version by just calling GOOLE
//but hurray, didn't seem to work cos either dafny didn't like binding in set comprehensions
//or I'm too dafy to write them correctly
decreases allAMFOs(soup), 1000
  requires AllReady(flatten(soup)) && pivot.Ready()

   ensures collectBeyondPivot(soup,pivot) <= flatten(soup)
   ensures collectOutsideAvoiding(soup,pivot) <= flatten(soup)
   ensures collectOwnerAvoiding(soup,pivot) <= flatten(soup)
   ensures collectStrictlyInside(soup,pivot) <= flatten(soup)

   ensures (collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot)) == flatten(soup)
{
   var rv := flownerOnlyPivot(soup,pivot);
   assert AllReady(flatten(rv));
   flownerOnly_collectBeyond_RESULT(soup,pivot,rv);
   assert rv == collectBeyondPivot(soup,pivot);

   assert rv == if (pivot in flatten(soup)) then (pivot.AMFO) else {};

   var cOA := collectOwnerAvoiding(soup,pivot);
   MILLION_DOLLAR_DREAM(soup, pivot, cOA);
   assert flatten(soup) >= cOA >= (flatten(soup) - pivot.AMFO);

   if (pivot !in flatten(soup)) {
      assert forall x <- flatten(soup) :: not(inside(x,pivot));
      collectOwnerAvoiding_NOPIVOT(soup,pivot,cOA);
      assert cOA == flatten(soup) == collectOwnerAvoiding(soup,pivot);
      assert collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot) == flatten(soup)
        by {
            assert collectBeyondPivot(soup,pivot) == {};
            assert collectOwnerAvoiding(soup,pivot) ==  flatten(soup);
            SetPlus0(flatten(soup));
            assert {} + flatten(soup) == flatten(soup);
            assert collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot) == flatten(soup);
        }
      return;
   }

   assert (pivot in flatten(soup));
      assert collectBeyondPivot(soup,pivot) == pivot.AMFO;
      assert flatten(soup) >= pivot.AMFO;
      assert cOA >= (flatten(soup) - pivot.AMFO);
      assert ((flatten(soup) - pivot.AMFO) + pivot.AMFO) >= flatten(soup);
      assert cOA + pivot.AMFO >= flatten(soup);
      SetMinus1Plus1(flatten(soup), pivot.AMFO);
      assert ((flatten(soup) - pivot.AMFO) +  pivot.AMFO) == flatten(soup);
      assert collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot) == flatten(soup)
        by {
            assert collectBeyondPivot(soup,pivot) == pivot.AMFO;
            assert collectOwnerAvoiding(soup,pivot) >= (flatten(soup) - pivot.AMFO);
            SetXMinusXPlusX(flatten(soup), cOA, pivot.AMFO);
//            assert collectOwnerAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot) == flatten(soup);
            assert collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot) == flatten(soup);
        }
      return;
}


lemma SHEFFIELD(soup : OWNR, pivot : Object)
decreases allAMFOs(soup), 1000
 requires forall seed <- soup :: seed.Ready()
 requires pivot.Ready()
  requires AllReady(flatten(soup)) && pivot.Ready()
  ensures collectOwnerAvoiding(soup,pivot) >= collectOutsideAvoiding(soup,pivot)
{
  forall seed <- soup
    ensures (collectObjectOwnerAvoiding(seed,pivot) >= collectObjectOutsideAvoiding(seed,pivot))
    {
    LIZ_TRUZZZZZ(seed,pivot);
    }

}

//       assert forall o <- flatten(soup) :: o.AMFO <= flatten(soup);
//       assert forall o <- flatten(soup) :: pivot !in o.AMFO;
//       assert forall o <- flatten(soup) :: outside(o,pivot);
//       assert forall o <- flatten(soup) | o != pivot :: collectObjectOwnerAvoiding(o,pivot) == o.AMFO;
//       assert (pivot !in flatten(soup)) ==> forall o <- flatten(soup) :: o != pivot;
//       assert forall o <- flatten(soup) :: o != pivot;

//
// lemma RORY_TORY(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
//    //set comp defn of cOA is "subset" of coA defn
//    //verified 28 Oct 2026
//    decreases allAMFOs(soup), 2
//    requires forall o <- soup :: o.Ready()
//    requires pivot.Ready()
//    requires forall r <- rv0 :: r.Ready()
//    requires forall r <- rv1 :: r.Ready()
//    requires rv0 == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
//    requires rv1 == collectOwnerAvoiding(soup,pivot)
//
//     ensures rv0 == rv1
//  {
//    assert rv0 == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo);
//    assert rv1 == collectOwnerAvoiding(soup,pivot);
//    RORY_TORY(soup,pivot,rv0,rv1);
//    assert rv0 == rv1;
//
//       assert collectOwnerAvoiding(soup,pivot) == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo);  //breaks
//
//       assert collectOwnerAvoiding(soup,pivot) == (set o <- soup, ooo <- o.AMFO :: ooo);
//       assert collectOwnerAvoiding(soup,pivot) == flatten(soup);
//   }


lemma OTHER_TORY(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
//the obvious / expected link between  collectObjectOwnerAvoiding and collectOwnerAvoiding
   //functional cOA is "subset" of set comprehension defn
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires forall r <- rv0 :: r.Ready()
   requires forall r <- rv1 :: r.Ready()
   requires rv0 == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
   requires rv1 == collectOwnerAvoiding(soup,pivot)
    ensures forall r <- rv1:: r in rv0
    ensures rv0 <= rv1
  //  ensures rv0 == rv1
{
   if (soup == {})
     {
      assert rv0 == {};
      assert rv1 == {};
      assert rv0 == rv1;
      return;
     }

    forall r <- rv1 ensures (r in rv0)
       {
        assert exists seed <- soup :: (r in collectObjectOwnerAvoiding(seed,pivot));
       }

    assert forall r <- rv1 :: r in rv0;

//    assert forall r <- rv1 :: r in rv0;
}

lemma RORY_TORY(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
//the obvious / expected link between  collectObjectOwnerAvoiding and collectOwnerAvoiding
   //set comp defn of cOA is "subset" of coA defn
   //verified 28 Oct 2026
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires forall r <- rv0 :: r.Ready()
   requires forall r <- rv1 :: r.Ready()
   requires rv0 == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
   requires rv1 == collectOwnerAvoiding(soup,pivot)
    ensures rv0 == rv1
{
  HALF_TORY(soup,pivot,rv0,rv1);
  OTHER_TORY(soup,pivot,rv0,rv1);
}




lemma HALF_TORY(soup : Owner, pivot : Object, rv0 : set<Object>, rv1 : set<Object>)
////the obvious / expected link between  collectObjectOwnerAvoiding and collectOwnerAvoiding
   //set comp defn of cOA is "subset" of coA defn
   //verified 28 Oct 2026
   decreases allAMFOs(soup), 2
   requires forall o <- soup :: o.Ready()
   requires pivot.Ready()
   requires forall r <- rv0 :: r.Ready()
   requires forall r <- rv1 :: r.Ready()
   requires rv0 == (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)
   requires rv1 == collectOwnerAvoiding(soup,pivot)
    ensures forall r <- rv0 :: r in rv1
    ensures rv0 <= rv1
  //  ensures rv0 == rv1
{
//    if (soup == {})
//      {
//       assert rv0 == {};
//       assert rv1 == {};
//       assert rv0 == rv1;
//       return;
//      }
//
//     assert forall r <- rv0 :: r in rv1;

//    assert forall r <- rv1 :: r in rv0;
}


lemma {:timeLimit 6} ONLY_PIVOT(soup : OWNR, pivot : Object, rv : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()

  requires || (flownerOnlyPivot(soup,pivot) == rv)
           || (flattenOnlyPivot(soup,pivot) == rv)
           || (collectBeyondPivot(soup,pivot) == rv)

   ensures ((pivot  in flownerAll(soup)) ==> (rv == pivot.AMFO))
   ensures ((pivot  in flatten(soup))  ==> (rv == pivot.AMFO))

   ensures ((pivot !in flownerAll(soup)) && (pivot !in flatten(soup)))  ==> (rv == {})

   ensures collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot) == flownerOnlyPivot(soup,pivot) == rv
 {
   assume AllReady(flatten(soup));
   assume pivot.Ready();

if (collectBeyondPivot(soup,pivot) == rv)
     {
     LEMMA_shortcutVSflatten2(soup, pivot, collectBeyondPivot(soup, pivot), flattenOnlyPivot(soup, pivot));
     FLOWNER_FLATTEN_TODO_FOR_ALL(soup,pivot);
     return;
      }

if (flattenOnlyPivot(soup,pivot) == rv)
  {
    LEMMA_shortcutVSflatten2(soup, pivot, collectBeyondPivot(soup, pivot), flattenOnlyPivot(soup, pivot));
    FLOWNER_FLATTEN_TODO_FOR_ALL(soup,pivot);
    return;
  }

if (flownerOnlyPivot(soup,pivot) == rv)
  {
   flownerOnly_collectBeyond_RESULT(soup,pivot,rv);
   FLOWNER_FLATTEN_TODO_FOR_ALL(soup,pivot);
   return;
  }

assert false;

}



lemma FLOWNER_SHORTCUT_OnlyBeyond(soup : OWNR, pivot : Object, rv : Owner)
 //verified 21 Sep 2026
  requires AllReady(flatten(soup)) && pivot.Ready()
   ensures collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot)
   ensures (collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot) == {}) || (collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot) == pivot.AMFO)

   ensures collectBeyondPivot(soup, pivot) == flownerOnlyPivot(soup, pivot)
   ensures (collectBeyondPivot(soup, pivot) == flownerOnlyPivot(soup, pivot) == {}) || (collectBeyondPivot(soup, pivot) == flownerOnlyPivot(soup, pivot) == pivot.AMFO)
{
  LEMMA_shortcutVSflatten2(soup, pivot, collectBeyondPivot(soup, pivot), flattenOnlyPivot(soup, pivot));
}



lemma  STUPIDLY_HAPPY_To_OnlyPivot(xo : Owner, xb : Owner,
      xo_sp : FlownerSplit, xb_sp : FlownerSplit, pivot : Object)
 //verified 21Sep2026
  requires AllReady(flatten(xo)) && AllReady(flatten(xb))
  requires xo_sp.fAll >= xb_sp.fAll // or should this be stupid happy or something???
//  requires stupidlyHappy(xo,xb,pivot)      //ISNT THIS PRETTY MUCH CIRCULAR:??
  requires pivot.Ready()
  requires flownerSplitOK(xo, pivot, xo_sp)
  requires flownerSplitOK(xb, pivot, xb_sp)

   ensures xo_sp.fAll == flownerAll(xo)
   ensures xb_sp.fAll == flownerAll(xb)
   ensures xo_sp.fPvt == flownerOnlyPivot(xo, pivot)
   ensures xb_sp.fPvt == flownerOnlyPivot(xb, pivot)

   ensures (pivot  in xo_sp.fAll) ==> (xo_sp.fPvt == pivot.AMFO)
   ensures (pivot !in xo_sp.fAll) ==> (xo_sp.fPvt == {})
   ensures (pivot  in xb_sp.fAll) ==> (xb_sp.fPvt == pivot.AMFO)
   ensures (pivot !in xb_sp.fAll) ==> (xb_sp.fPvt == {})
   ensures (pivot  in xb_sp.fAll) ==> (pivot  in xo_sp.fAll)
{
   UNPACK_flownerSplitOK(xo,pivot,xo_sp);
   UNPACK_flownerSplitOK(xb,pivot,xb_sp);

      ONLY_PIVOT(xo,pivot,xo_sp.fPvt);
      ONLY_PIVOT(xb,pivot,xb_sp.fPvt);
}


///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// other lemmas about on the results of the flowner functions
////
////




lemma {:timeLimit 30} FLOWNER_ALL_ALL(soup : OWNR, pivot : Object)
//can be replaced with split.Valid()
 //verified 20 Sep 2026 / 27 Oct 2026
  requires AllReady(flatten(soup)) && pivot.Ready()  //GOTTA GET RIDDA THIS SHITE
  requires AllReady(soup)
  requires forall seed <- soup :: seed.Ready()

   ensures flownerAll(soup) == flownerStrictlyInside(soup,pivot) + flownerStrictlyOutside(soup,pivot) + flownerOutsidePivot(soup,pivot)
   ensures flownerOutsidePivot(soup,pivot) == (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))

   ensures flownerAll(soup) == flownerStrictlyInside(soup,pivot) +  flownerStrictlyOutside(soup,pivot) + (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))
   ensures flownerAll(soup) == flownerStrictlyInside(soup,pivot) +  flownerPivotlyOutside(soup,pivot)

   ensures                     flownerStrictlyInside(soup,pivot) !! (flownerStrictlyOutside(soup,pivot) + flownerOutsidePivot(soup,pivot))
   ensures                     flownerStrictlyInside(soup,pivot) !! flownerPivotlyOutside(soup,pivot)

   ensures flownerEverythingOutside(soup,pivot) == flownerStrictlyOutside(soup,pivot) + flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot)
   ensures flownerPivotlyOutside(soup,pivot) == flownerStrictlyOutside(soup,pivot) + flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot)
{}





lemma WITHOUT_PIVOT_0(o : Object, pivot : Object, owner : Object)
  requires o.Ready() && pivot.Ready() && owner.Ready()
  requires inside(o, owner)
   ensures ownerDisjunctPivot(o,pivot,owner) <==> (ownerStrictlyOutside(o,pivot,owner)        || ownerExceptPivot(o,pivot,owner))
   ensures ownerDisjunctPivot(o,pivot,owner) <==> (ownerStrictlyOutside(o,pivot,owner)        || (pivotlyOutside(owner,pivot) && exceptPivot(o,pivot,owner)))
   ensures ownerDisjunctPivot(o,pivot,owner) <==> ((outside(owner,pivot) && outside(o,pivot)) || ownerExceptPivot(o,pivot,owner))
   ensures ownerDisjunctPivot(o,pivot,owner) <==> ((outside(owner,pivot) && outside(o,pivot)) || (pivotlyOutside(owner,pivot) && exceptPivot(o,pivot,owner)))

   ensures ownerStrictlyOutside(o,pivot,owner) <==> (outside(owner,pivot) && outside(o,pivot))

   ensures ownerExceptPivot(o,pivot,owner)     <==> (pivotlyOutside(owner,pivot)                  && exceptPivot(o,pivot,owner))
   ensures ownerExceptPivot(o,pivot,owner)     <==> (((outside(owner,pivot) || (owner == pivot))) && exceptPivot(o,pivot,owner))

   ensures exceptPivot(o,pivot,owner) <==>  (inside(o, pivot) && inside(o,owner) && outside(pivot, owner))
   ensures exceptPivot(o,pivot,owner) <==>  (inside(o, pivot) &&                    outside(pivot, owner))

   ensures ownerExceptPivot(o,pivot,owner)     <==> (((outside(owner,pivot) || (owner == pivot))) &&  (inside(o, pivot) && outside(pivot, owner)))

   ensures ownerDisjunctPivot(o,pivot,owner) <==>
          ( ||  (outside(owner,pivot)                      && outside(o,pivot))
            || ((outside(owner,pivot) || (owner == pivot)) && (inside(o,pivot) && outside(pivot,owner))) )
     {}


lemma WITHOUT_PIVOT_1(soup : OWNR, pivot : Object)
    requires AllReady(flatten(soup)) && pivot.Ready()
     ensures flownerDisjunctPivot(soup,pivot) == flownerStrictlyOutside(soup,pivot) + flownerExceptPivot(soup,pivot)
{}







lemma FLOWNER_EVERYTHING_OUTSIDE(soup : OWNR, pivot : Object)
  requires AllReady(flatten(soup)) && pivot.Ready()
   ensures flownerEverythingOutside(soup,pivot) == flownerPivotlyOutside(soup,pivot)
{}
//could merge these two, but thiss lets us be more specific when calling them,
lemma FLOWNER_EVERYTHING_EVERYTHING(soup : OWNR, pivot : Object)
  requires AllReady(flatten(soup)) && pivot.Ready()
   ensures flownerEverythingOutside(soup,pivot) == flownerStrictlyOutside(soup,pivot) + flownerOutsidePivot(soup,pivot)
   ensures flownerEverythingOutside(soup,pivot) == flownerStrictlyOutside(soup,pivot) + (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))
{}

lemma FLOWNER_EVERYTHING_EVERYWHERE(soup : OWNR, pivot : Object, FEO : Owner, FFO : Owner, FOP : Owner, FEP : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires FEO == flownerEverythingOutside(soup,pivot)
  requires FFO == flownerStrictlyOutside(soup,pivot)
  requires FOP == flownerOnlyPivot(soup,pivot)
  requires FEP == flownerExceptPivot(soup,pivot)
   ensures FEO == FFO + FOP + FEP
   ensures flownerEverythingOutside(soup,pivot) == flownerStrictlyOutside(soup,pivot) + (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))
{}

lemma FLOWNER_ALL_EVERYTHING(soup : OWNR, pivot : Object, ALL : Owner, SIN : Owner, FFO : Owner, FOP : Owner, FEP : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires ALL == flownerAll(soup)
  requires SIN == flownerStrictlyInside(soup,pivot)
  requires FFO == flownerStrictlyOutside(soup,pivot)
  requires FOP == flownerOnlyPivot(soup,pivot)
  requires FEP == flownerExceptPivot(soup,pivot)
   ensures ALL == SIN + FFO + FOP + FEP
   ensures flownerAll(soup) == flownerStrictlyInside(soup,pivot) + flownerStrictlyOutside(soup,pivot) + (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))
{
  FLOWNER_ALL_ALL(soup, pivot);
}


lemma FLOWNER_DISJOINT(soup : OWNR, pivot : Object)
  requires AllReady(flatten(soup)) && pivot.Ready()
   ensures flownerOnlyPivot(soup,pivot) !! flownerExceptPivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerOnlyPivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerExceptPivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerOnlyPivot(soup,pivot) !! flownerExceptPivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerOutsidePivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerOutsidePivot(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! flownerStrictlyOutside(soup,pivot)
   ensures flownerStrictlyInside(soup,pivot) !! (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot) + flownerStrictlyOutside(soup,pivot))
   ensures flownerStrictlyInside(soup,pivot) !! (flownerOutsidePivot(soup,pivot) + flownerStrictlyOutside(soup,pivot))
{}


lemma FLOWNER_CONJOINT(soup : OWNR, pivot : Object, FIO : Owner, FOP : Owner, FEP : Owner)
 //seems to be doing a fuckload of work to get fOutP == fOnlyP + fExceptP
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires FOP == flownerOnlyPivot(soup,pivot)
  requires FEP == flownerExceptPivot(soup,pivot)
  requires FIO == flownerOutsidePivot(soup,pivot)
   ensures FIO == FOP + FEP
   ensures flownerOutsidePivot(soup,pivot) == (flownerOnlyPivot(soup,pivot) + flownerExceptPivot(soup,pivot))
{
   forall o <- soup, owner <- o.AMFO ensures (true) //by
     {
      PART_INSIDE_OWNER(soup,pivot);
      assert inside(o, owner);

      assert (owner in FOP) ==>  (owner in FIO);
      assert (owner in FEP) ==>  (owner in FIO);
      assert (owner in FIO) ==> ((owner in FOP) || (owner in FEP));
      assert (owner in FIO) ==> ((owner in FOP) != (owner in FEP));

      assert ownerOnlyPivot(o,pivot,owner)   ==>  pivotlyOutside(owner,pivot) && onlyPivot(o,pivot,owner);
      assert ownerExceptPivot(o,pivot,owner) ==>  pivotlyOutside(owner,pivot) && exceptPivot(o,pivot,owner);

      assert ownerOnlyPivot(o,pivot,owner)   <==  pivotlyOutside(owner,pivot) && onlyPivot(o,pivot,owner);
      assert ownerExceptPivot(o,pivot,owner) <==  pivotlyOutside(owner,pivot) && exceptPivot(o,pivot,owner);

      assert ownerOnlyPivot(o,pivot,owner)   <==> pivotlyOutside(owner,pivot) && onlyPivot(o,pivot,owner);
      assert ownerExceptPivot(o,pivot,owner) <==> pivotlyOutside(owner,pivot) && exceptPivot(o,pivot,owner);

      assert flownerOutsidePivot(soup,pivot) >= FIO;
      assert flownerOutsidePivot(soup,pivot) <= FIO;

//      assert ownerOutsidePivot(o,pivot,owner) == outsidePivot(o,owner,pivot);

//      assert flownerOutsidePivot(soup,pivot) >= FIO;

     }
}






lemma SET_SPLIT(o : Object, a : Owner, b : Owner)
  requires o in (a + b)
  requires o !in a
   ensures o in b
{}

lemma FLOWNER_JOINT(soup : OWNR, pivot : Object, FIO : Owner, FOP : Owner, FEP : Owner)
 //delete in favour of FLOWNER_ALL_ALL?
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires FOP == flownerOnlyPivot(soup,pivot)
  requires FEP == flownerExceptPivot(soup,pivot)
  requires FIO == flownerOutsidePivot(soup,pivot)
   ensures FIO == FOP + FEP
   ensures FOP !! FEP
{}



lemma FLOWNER_JOINT2(soup : OWNR, pivot : Object, FA : Owner, FB : Owner, FC : Owner)
  requires AllReady(flatten(soup)) && pivot.Ready()
  requires FA == flownerAll(soup)
  requires FB == flownerStrictlyInside(soup,pivot)
  requires FC == flownerPivotlyOutside(soup,pivot)
   ensures FA == FB + FC
   ensures FB !! FC
{}


lemma FLOWNER_JOINT2x2(soup0 : OWNR, soup1 : OWNR, pivot : Object)
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flownerAll(soup0) >= flownerAll(soup1)
   ensures flownerStrictlyInside(soup0,pivot) !! flownerPivotlyOutside(soup0,pivot)
   ensures flownerStrictlyInside(soup1,pivot) !! flownerPivotlyOutside(soup1,pivot)
//   ensures flownerStrictlyInside(soup0,pivot) >= flownerStrictlyInside(soup1,pivot)
//   ensures flownerPivotlyOutside(soup0,pivot) >= flownerPivotlyOutside(soup1,pivot)
//   ensures (flownerStrictlyInside(soup0,pivot) + flownerStrictlyInside(soup1,pivot))
//    !! (flownerStrictlyInside(soup0,pivot) + flownerPivotlyOutside(soup1,pivot))
{}





///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
////
//// random spare lemmers
////
////


lemma PART_INSIDE_OWNER(soup : OWNR, pivot : Object)
//sort of an assertion that rememnbers parts are inside their owners
//
// when we iterate throught the "soup"  an the input list of stuff
// we'll nested-co-iterate (or is that cosubiterate? or subcoiterater??)
// therough all the owners of that part
// well this makes it easy to say that in a way that seems to get reliably
// into the middle or rhs of foralls or set comps.
  requires AllReady(flatten(soup)) && pivot.Ready()
  ensures forall o <- soup, owner <- o.AMFO :: inside(o, owner)
  ensures forall o <- soup :: o.Ready()
  ensures forall o <- soup, owner <- o.AMFO :: owner in flownerAll(soup)
{}





lemma EXISTENTIAL_FUCKED(soup0 : Owner, soup1 : Owner, s : Object, pivot : Object, owner : Object, o : Object)
 //any ideas about wtf this does?
  requires AllReady(flatten(soup0)) && AllReady(flatten(soup1)) && pivot.Ready()
  requires flatten(soup0) >= flatten(soup1)


  requires stupidlyHappy(soup0, soup1, pivot)


  requires s in soup1
   ensures s in flatten(soup0)
  requires outside(s,pivot)
   ensures outside(s,pivot)

  requires owner in s.AMFO
   ensures inside(s,owner)
  requires owner in flatten(soup1)
   ensures owner in flatten(soup0)
  requires outside(owner,pivot)
   ensures outside(owner,pivot)

  requires s in o.AMFO

   ensures inside(o,s)
  requires o in soup0
   ensures o in flatten(soup0)
  // requires outside(o,pivot) //needs this to verify! --- either that or stupidlyHappy??
  //  ensures outside(o,pivot)

   requires forall q <- flatten(soup0) :: q.Ready()

  requires ownerStrictlyOutside(s,pivot,owner)
// ensures ownerStrictlyOutside(o,pivot,owner)   //neds o outside pivot to verify
   ensures (exists o <- soup0 :: (outside(o,pivot) && inside(o,s)))
   ensures (exists o <- soup0 |  (outside(o,pivot) && inside(o,s)) :: ownerStrictlyOutside(o,pivot,owner))   //but stupidlyHappy is enough if reframed comme ca


  {
    assert stupidlyHappy(soup0, soup1, pivot);
    assert (forall s <- soup1 | outside(s,pivot) :: exists o <- soup0 :: outside(o,pivot) && inside(o,s));
    assert s in soup1; assert outside(s,pivot);
    assert exists o <- soup0  :: outside(o,pivot) && inside(o,s);
    assert exists o <- soup0  :: (outside(o,pivot) && inside(o,s)) ==> ownerStrictlyOutside(o,pivot,owner);

    assert (forall r <- soup1 | outside(r,pivot) :: exists s <- soup0 :: outside(s,pivot) && inside(s,r));
    assert (exists o <- soup0  :: (outside(o,pivot) && inside(o,s)) ==> ownerStrictlyOutside(o,pivot,owner));
    assert (exists o <- soup0 | (outside(o,pivot) && inside(o,s)) :: ownerStrictlyOutside(o,pivot,owner));

  }




lemma ownerStrictlyOutside_OUTSIDE(o : Object, pivot : Object, owner : Object)
  requires o.Ready() && pivot.Ready() && owner.Ready()
  requires inside(o, owner)
  requires ownerStrictlyOutside(o,pivot,owner)
   ensures outside(owner,pivot)
   ensures outside(o,pivot)
{}




lemma SLUTTY(soup : Owner, pivot : Object, rv : Owner, other : Object, m : Klon)
 //verfies!!!his just an alternative "flatten" lemmer?
 //seems ot be sometihgn about strictly inside
 // is t
  requires AllReady(flatten(soup)) && pivot.Ready() && AllReady(flatten(rv))
  requires flownerStrictlyInside(soup,pivot) == rv
  requires klonCalid(m)
   requires pivot == m.o

   ensures forall r <- rv :: r in flatten(soup)
   ensures forall r <- rv :: strictlyInside(r,pivot)
   ensures forall owner <- rv :: exists o <- soup | owner in o.AMFO ::
          (PART_INSIDE_OWNER(soup,pivot);  ownerStrictlyInside(o,pivot,owner))
   ensures forall r <- flatten(soup) | strictlyInside(r,pivot) :: r in rv

   requires other in flatten(soup)
   requires strictlyInside(other,pivot)
    ensures other in rv

   requires flatten(soup) <= m.m.Keys
{
 flownerStrictlyInside_RESULT(soup,pivot,rv);
 assert forall r <- flatten(soup) | strictlyInside(r,pivot) :: r in rv;
}


predicate split01(s0 : FlownerSplit, s1 : FlownerSplit) : (rv : bool)
   {
      && (s0.Valid())
      && (s1.Valid())
      && (s0.pivot == s1.pivot)
      && (s0.fAll >= s1.fAll)   //flattened all
   }

 lemma SPLIT01MONOTONIC(s0 : FlownerSplit, s1 : FlownerSplit)
   requires split01(s0,s1)
    ensures (s0.fAll >= s1.fAll)
    ensures (s0.fSin >= s1.fSin)
//  ensures (s0.fOut >= s1.fOut)
    ensures (s0.fPvt >= s1.fPvt)
   {
   assume AllReady(s0.fAll);
   assume AllReady(s1.fAll);
   assume s0.pivot.Ready();
   assume s1.pivot.Ready();
    RAINHILL(s0,s1);
    }

lemma YBOUNDEN(s0 : FlownerSplit, s1 : FlownerSplit)
   requires AllReady(s0.fAll)
   requires AllReady(s1.fAll)
   requires s0.pivot.Ready()
   requires s1.pivot.Ready()
   requires split01(s0,s1)

  requires trollsBetterMindTheirOwnfFuckingBusiness(s0.soup,s1.soup,s0.pivot)

//   requires stupidlyHappy(s0.soup, s1.soup, s0.pivot)
    ensures (s0.fSin >= s1.fSin)
//    ensures (s0.fOut+s0.fPvt >= s1.fOut+s1.fPvt)
    ensures (s0.fOut >= s1.fOut)
    ensures (s0.fPvt >= s1.fPvt)
{
    assert s0.Valid(); s0.ExtraValid();
    assert s1.Valid(); s1.ExtraValid();


    UNPACK_flownerSplitOK(s0.soup,s0.pivot,s0);
    UNPACK_flownerSplitOK(s1.soup,s1.pivot,s1);
//  flownerAll_NOEXCEPT(s0.soup,s1.soup,s0.pivot);


RAINHILL(s0,s1);
BLACKBROOK(s0,s1);

//     assert s0.pivot == s1.pivot;
//     assert (s0.pivot in s0.fAll) <== (s1.pivot in s1.fAll);
//     assert s0.fPvt == collectBeyondPivot(s0.soup,s0.pivot);
//     assert s1.fPvt == collectBeyondPivot(s1.soup,s1.pivot);
//     assert s0.fPvt >= s1.fPvt;
//
//
//     assert s0.fOut == collectOutsideAvoiding(s0.soup,s0.pivot);
//     assert s1.fOut == collectOutsideAvoiding(s1.soup,s1.pivot);
//     assert s0.fOut >= s1.fOut;


    var cO0 := collectOutside(s0.soup,s0.pivot);
    var cO1 := collectOutside(s1.soup,s1.pivot);

    collectOutside_RESULT2(s0.soup,s0.pivot);
    collectOutside_RESULT2(s1.soup,s1.pivot);
    assert cO0 >= cO1;
}

lemma RAINHILL(s0 : FlownerSplit, s1 : FlownerSplit)
   requires AllReady(s0.fAll)
   requires AllReady(s1.fAll)
   requires s0.pivot.Ready()
   requires s1.pivot.Ready()
   requires split01(s0,s1)
    ensures (s0.fPvt >= s1.fPvt)
{
    assert s0.pivot == s1.pivot;
    assert (s0.pivot in s0.fAll) <== (s1.pivot in s1.fAll);
    assert s0.fPvt == collectBeyondPivot(s0.soup,s0.pivot);
    assert s1.fPvt == collectBeyondPivot(s1.soup,s1.pivot);
    assert (s0.pivot in s1.fAll) ==> ((s1.fPvt == s0.pivot.AMFO) && (s0.fPvt == s1.fPvt));
    assert s0.fPvt >= s1.fPvt;
}


 lemma BLACKBROOK(s0 : FlownerSplit, s1 : FlownerSplit)
   requires AllReady(s0.fAll)
   requires AllReady(s1.fAll)
   requires s0.pivot.Ready()
   requires s1.pivot.Ready()
   requires split01(s0,s1)

   requires trollsBetterMindTheirOwnfFuckingBusiness(s0.soup,s1.soup,s0.pivot)   //or do verson with collectOutsideAvoidingFrom??

    ensures (s0.fOut >= s1.fOut)
{
    assert s0.pivot == s1.pivot;
    assert (s0.pivot in s0.fAll) <== (s1.pivot in s1.fAll);
    assert s0.fOut == collectOutsideAvoiding(s0.soup,s0.pivot);
    assert s1.fOut == collectOutsideAvoiding(s1.soup,s1.pivot);

//forall r <- collectOutsideAvoiding(soup1,pivot) :: strictlyInside(r,pivot) || not(inside(pivot,r))
HXBDXN_BRXDGE(s0.soup,s1.soup,s0.pivot);


    assert s0.fAll >= s1.fAll;
    assert s0.fAll >= s1.fAll >= s1.fOut;
}

//
//     assert forall seed <- s1.soup, owner <- seed.AMFO :: (seed in s0.fAll) && (owner in s0.fAll);
//
//     WARRINGTON(s0.soup,s0.pivot);
//     WARRINGTON(s1.soup,s1.pivot);
//
//     assert forall r <- collectOutsideAvoiding(s0.soup,s0.pivot) ::
//        exists seed <- s0.soup :: (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot));
//     assert forall r <- collectOutsideAvoiding(s1.soup,s0.pivot) ::
//        exists seed <- s1.soup :: (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot));
//
//     assert s0.fAll >= s1.fAll >= s1.fOut;
//
//     assert forall r <- s1.fOut :: r in s1.fAll;
//     assert forall r <- s1.fOut :: r in s0.fAll;
//
//     assert forall r <- s1.fOut ::
//        exists seed <- s1.soup :: (
//         && (r in s1.fOut)
//         && (r in s0.fAll)
//         && (seed in s0.fAll)
//         && (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot))
// //        && (r in collectObjectOutsideAvoiding(seed,s0.pivot))
// //        && (r in collectOutsideAvoiding(s1.soup,s1.pivot))
// //        && (r in s0.fOut)
//         );
//
// WARRINGTON0(s1.soup,s0.pivot,s0.soup);
// assert s0.fAll >= s1.fAll == flatten(s1.soup);
// assert forall r <- flatten(s1.soup) :: exists seed <- s0.fAll ::
//               (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot)) ==> (r in collectOutsideAvoiding(s1.soup,s0.pivot));
// assert forall r <- flatten(s1.soup) :: exists seed <- s0.fAll ::
//               (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot)) ==> (r in collectOutsideAvoiding(s0.soup,s0.pivot));
//
// assert forall r <- flatten(s1.soup) :: exists seed <- s0.fAll ::
//              (fromPartToWholeWithoutTheTroll(seed,r,s0.pivot) && outside(r,s0.pivot)) ==>
//                       (r in collectOutsideAvoiding(s1.soup,s0.pivot)) ==>  (r in collectOutsideAvoiding(s0.soup,s0.pivot));
//
//     // assert forall r <- s1.fAll::
//     //    exists seed <-  s0.fAll : :: (
//     //     && (r in collectObjectOutsideAvoiding(seed,s0.pivot))
//     //     && (r in collectOutsideAvoiding(s0.soup,s0.pivot))
//     //    );
//
// //    assume s0.fOut >= s1.fOut;
//     assert s0.fOut >= s1.fOut;open
// }



lemma TransExclusion0(seed : Object, pivot : Object)
  //or should be part/whole?
   requires seed.Ready()
   requires pivot.Ready()
   requires not( inside(seed, pivot) )
    ensures pivot !in seed.AMFO
    ensures forall r <- seed.AMFO :: pivot !in r.AMFO
    ensures forall r <- seed.AMFO :: not( inside(r, pivot) )
{}

lemma TransExclusion1(seed : Object, pivot : Object)
  //or should be part/whole?
   requires seed.Ready()
   requires pivot.Ready()
   requires pivot !in seed.AMFO
    ensures not( inside(seed, pivot) )
    ensures forall r <- seed.AMFO :: pivot !in r.AMFO
    ensures forall r <- seed.AMFO :: not( inside(r, pivot) )
{}

//
// lemma RUNCORN4(seed : Object, owner : Object, pivot : Object)
//   decreases seed.AMFO, 100
//    requires seed.Ready()
//    requires owner.Ready()
//    requires pivot.Ready()
//     ensures collectObjectOwnerAvoiding(seed,pivot) <= seed.AMFO
//     ensures owner in collectObjectOwnerAvoiding(seed,pivot)
//                     <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot)
//
// {
//   RUNCORN3(seed, owner, pivot);
//   assert owner in collectObjectOwnerAvoiding(seed,pivot)
//                     <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);
//
//   assert owner in collectObjectOutsideAvoiding(seed,pivot)
//                     <==> (fromPartToWholeWithoutTheTroll(seed,owner,pivot) && (outside(owner,pivot)));
//
//   assert (owner in collectObjectOutsideAvoiding(seed,pivot))
//                     <==> (owner in collectObjectOwnerAvoiding(seed,pivot) && (outside(owner,pivot)));
// }

lemma RUNCORN3(seed : Object, owner : Object, pivot : Object)
  decreases seed.AMFO, 5
   requires seed.Ready()
   requires owner.Ready()
   requires pivot.Ready()
    ensures collectObjectOwnerAvoiding(seed,pivot) <= seed.AMFO
    ensures owner in collectObjectOwnerAvoiding(seed,pivot)
                    <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot)
{
  if not(inside(seed,owner))
     {
        assert forall r <- collectObjectOwnerAvoiding(seed,pivot) :: inside(seed,r);
        assert owner !in  collectObjectOwnerAvoiding(seed,pivot);
        assert fromPartToWholeWithoutTheTroll(seed,owner,pivot) ==> inside(seed,owner);
          assert not( fromPartToWholeWithoutTheTroll(seed,owner,pivot) );
          return;
   }

    if (seed == pivot)
       {
          assert collectObjectOwnerAvoiding(seed,pivot) == {};
          assert not( fromPartToWholeWithoutTheTroll(seed,owner,pivot) );
          return;
        }

    if (outside(seed,pivot))
        {
          assert collectObjectOwnerAvoiding(seed,pivot) == seed.AMFO;
          assert not(seed.AMFO >= pivot.AMFO);
          assert pivot !in seed.AMFO;
          TransExclusion1(seed,pivot);
          assert fromPartToWholeWithoutTheTroll(seed,owner,pivot) == (owner in seed.AMFO);
          return;
        }

  if (seed == owner)
      {
        assert seed in collectObjectOwnerAvoiding(seed,pivot);
        assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);
        return;
      }

    FUCKED_Inside_to_Strictly(seed,pivot);
    assert inside(seed,pivot);

    if (exists o <- seed.owner :: owner in  collectObjectOwnerAvoiding(o,pivot))
       {
          var o :| (o in seed.owner) && (owner in  collectObjectOwnerAvoiding(o,pivot));
          RUNCORN3(o,seed,pivot);
          assert owner in  collectObjectOwnerAvoiding(o,pivot);
          assert fromPartToWholeWithoutTheTroll(o,owner,pivot);
       }
    else
       {
         assert forall o <- seed.owner :: owner !in  collectObjectOwnerAvoiding(o,pivot);
         assert owner !in  collectObjectOwnerAvoiding(seed,pivot);
         assert not( fromPartToWholeWithoutTheTroll(seed,owner,pivot) );
       }


    assert owner in collectObjectOwnerAvoiding(seed,pivot)
                    <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);
}


lemma RUNCORN(soup : Owner, pivot : Object)
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
    ensures forall r <- collectOwnerAvoiding(soup,pivot) ::
               exists seed <- soup :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
    ensures forall seed <- soup ::
            forall r <- seed.AMFO ::
              fromPartToWholeWithoutTheTroll(seed,r,pivot) <==> (r in collectObjectOwnerAvoiding(seed,pivot))
    ensures forall seed <- soup ::
            forall r <- seed.AMFO ::
              fromPartToWholeWithoutTheTroll(seed,r,pivot) ==> (r in collectOwnerAvoiding(soup,pivot))
  {
    forall seed <- soup
      ensures forall r <- collectObjectOwnerAvoiding(seed,pivot) :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
      ensures forall r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)  ==> (r in collectOwnerAvoiding(soup,pivot))
      ensures forall r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot) <==> (r in collectObjectOwnerAvoiding(seed,pivot) )
    {
      RUNCORN2(seed,pivot);
    }
  }




lemma RUNCORN2(seed : Object, pivot : Object)
  /// converts cObjectOwnerA <==> fptwwTroll
  decreases seed.AMFO, 2
   requires seed.Ready()
   requires pivot.Ready()
    ensures collectObjectOwnerAvoiding(seed,pivot) <= seed.AMFO
    ensures forall r <- collectObjectOwnerAvoiding(seed,pivot) :: fromPartToWholeWithoutTheTroll(seed,r,pivot)

    ensures forall r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)  <==> (r in collectObjectOwnerAvoiding(seed,pivot) )
{
    forall r <- collectObjectOwnerAvoiding(seed,pivot)
      ensures fromPartToWholeWithoutTheTroll(seed,r,pivot)
      {
        RUNCORN3(seed,r,pivot);
      }
    forall r <- seed.AMFO
      ensures fromPartToWholeWithoutTheTroll(seed,r,pivot)  <==> (r in collectObjectOwnerAvoiding(seed,pivot) )
      {
        RUNCORN3(seed,r,pivot);
      }
}





lemma {:timeLimit 60} CROSBY(seed : Object, pivot : Object)
 ///verified in a seperate run w/ nightly 16 Nov 2026 - 21:27
  decreases seed.AMFO, 2
   requires seed.Ready()
   requires pivot.Ready()
   ensures ((collectObjectOutsideAvoiding(seed,pivot)) <= (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)))
   ensures ((collectObjectOutsideAvoiding(seed,pivot)) >= (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)))
   ensures ((collectObjectOutsideAvoiding(seed,pivot)) == (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)))
{
  if (outside(seed,pivot))
    {
      assert collectObjectOutsideAvoiding(seed,pivot) == seed.AMFO;
      assert collectObjectOwnerAvoiding(seed,pivot) == seed.AMFO;
      assert allOutside(seed.AMFO,pivot) == seed.AMFO;
      return;
    }
  if (seed == pivot)
    {
      assert collectObjectOutsideAvoiding(seed,pivot) == {};
      assert collectObjectOwnerAvoiding(seed,pivot) == {};
      assert allOutside({},pivot) == {};
      return;
    }
  FUCKED_Inside_to_Strictly(seed,pivot);
  assert strictlyInside(seed,pivot);

  assert collectObjectOutsideAvoiding(seed,pivot) == collectOutsideAvoiding(seed.owner,pivot);
  assert collectObjectOwnerAvoiding(seed,pivot) == {seed}+collectOwnerAvoiding(seed.owner,pivot);
  assert allOutside({seed},pivot) == {};

  forall s <- seed.owner
      ensures ((collectObjectOutsideAvoiding(s,pivot)) == (allOutside(collectObjectOwnerAvoiding(s,pivot), pivot)))
      {
        CROSBY(s,pivot);
      }

assert forall s <- seed.owner :: ((collectObjectOutsideAvoiding(s,pivot)) == (allOutside(collectObjectOwnerAvoiding(s,pivot), pivot)));

assert collectObjectOutsideAvoiding(seed,pivot) == collectOutsideAvoiding(seed.owner,pivot);
assert forall o <- seed.owner, ooo <- collectObjectOutsideAvoiding(o,pivot) :: ooo in collectOutsideAvoiding(seed.owner,pivot);
assert forall o <- collectObjectOutsideAvoiding(seed,pivot) ::
         exists s <- seed.owner, ooo <- collectObjectOutsideAvoiding(o,pivot) :: ooo in collectObjectOutsideAvoiding(seed,pivot);

assert collectObjectOwnerAvoiding(seed,pivot) == {seed}+collectOwnerAvoiding(seed.owner,pivot);
assert forall o <- seed.owner, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo in {seed}+collectOwnerAvoiding(seed.owner,pivot);
assert forall o <- collectObjectOwnerAvoiding(seed,pivot) ::
         exists s <- seed.owner, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo in collectObjectOwnerAvoiding(seed,pivot);



   assert ((collectObjectOutsideAvoiding(seed,pivot)) <= (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)));
   assert ((collectObjectOutsideAvoiding(seed,pivot)) >= (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)));
   assert ((collectObjectOutsideAvoiding(seed,pivot)) == (allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)));

        //   else (collectOutsideAvoiding(o.owner,pivot)) }
}
//   forall r <- collectObjectOutsideAvoiding(seed,pivot)
//       ensures (outside(r,pivot))
//       ensures (r in collectObjectOutsideAvoiding(seed,pivot))
//       ensures (r in collectObjectOwnerAvoiding(seed,pivot))
//       ensures (r in allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot))
//       {
//         assert outside(r,pivot);
//         assert r in collectObjectOutsideAvoiding(seed,pivot);
//         assert r in collectObjectOwnerAvoiding(seed,pivot);
//         assert ((r in collectObjectOwnerAvoiding(seed,pivot)) && (outside(r,pivot)))
//           <==>
//          (r in allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot));
//       }
//
//   forall r <- allOutside(collectObjectOwnerAvoiding(seed,pivot), pivot)
//       ensures (outside(r,pivot))
//       ensures (r in collectObjectOwnerAvoiding(seed,pivot))
//       ensures (r in collectObjectOutsideAvoiding(seed,pivot))
//       {
//       }
// }




lemma FUKOF(soup0 : Owner, soup1 : Owner, pivot : Object)
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()

ensures forall r <- collectOutsideAvoiding(soup1,pivot) :: not(strictlyInside(r,pivot))
{ }



lemma FUKU(sub : Object, part : Object, whole : Object, troll : Object)
//extend fromPartToWholeWithoutTheTroll down to sub.
 decreases sub.AMFO
  // requires sub.Ready()
  // requires part.Ready()
  // requires whole.Ready()
  // requires troll.Ready()
   requires fromPartToWholeWithoutTheTroll(part,whole,troll)
   requires fromPartToWholeWithoutTheTroll(sub,part,troll)
    ensures fromPartToWholeWithoutTheTroll(sub,whole,troll)
{
  assume sub.Ready();
  assume part.Ready();
  assume whole.Ready();
  assume troll.Ready();

  if (sub == part) {
        return;
  }

  assert exists o <- sub.owner :: fromPartToWholeWithoutTheTroll(o,part,troll);
  var o :| ((o in sub.owner) && fromPartToWholeWithoutTheTroll(o,part,troll));

  FUKU(o,part,whole,troll);
  return;
 }


//
//
// lemma HEBDEN_BRIDGE(soup0 : Owner, soup1 : Owner, pivot : Object)
//    requires forall o <- flatten(soup0) :: o.Ready()
//    requires forall o <- flatten(soup1) :: o.Ready()
//    requires pivot.Ready()
//
//    requires flatten(soup0) >= flatten(soup1)
//  ////TROLLHOLE   requires forall r <- collectOutsideAvoiding(soup1,pivot) :: strictlyInside(r,pivot) || not(inside(pivot,r))
// ////TROLLHOLE     requires forall r <- collectOutsideAvoiding(soup1,pivot) ::  not(inside(pivot,r))
//
//   requires trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot)
//
//    ensures forall r <- collectOutsideAvoiding(soup1,pivot) ::  r in collectOutsideAvoiding(soup0,pivot)
//    ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
// {
//   assert flatten(soup0) >= flatten(soup1);
//   assert forall seed1 <- soup1 :: exists seed0 <- soup0 :: inside(seed0,seed1);
//      var troll := pivot;
//
//    forall part <- soup1,  whole <- part.AMFO ensures
//       (whole in collectObjectOutsideAvoiding(part,pivot))
//       <==>
//       (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll)))
//       {
//       WARRINGTON(soup1,pivot);
//       }
//
//    forall sub <- soup0,  part <- sub.AMFO ensures
//       (part in collectObjectOutsideAvoiding(sub,pivot))
//       <==>
//       (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)))
//       {
//       WARRINGTON(soup0,pivot);
//       }
//
//
//   forall sub <- soup0, part <- sub.AMFO, whole <- part.AMFO |
//        && (part in soup1)
//        && (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)))
//        && (part in collectOutsideAvoiding(soup0,pivot))
//        && (whole in collectOutsideAvoiding(soup1,pivot))
//     ensures (whole in collectOutsideAvoiding(soup1,troll))
//     ensures (whole in collectOutsideAvoiding(soup0,troll))
//     {
//       assert fromPartToWholeWithoutTheTroll(sub,part,troll);
//       FUKU(sub,part,whole,troll);
//     }
// //|| (part == whole) || (exists x <- part.owner :: fromPartToWholeWithoutTheTroll(x, whole, troll))
// //fromPartToWholeWithoutTheTroll(sub,part,troll)
//
//  forall  sub <- soup0, part <- soup1, whole <- part.AMFO |
//    && (whole in collectOutsideAvoiding(soup1,pivot) )
//    && (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)))
//    ensures  (  whole in collectOutsideAvoiding(soup0,pivot)  )
//     {
//       WARRINGTON(soup1, pivot);
//       WARRINGTON(soup0, pivot);
//       assert (whole in collectOutsideAvoiding(soup1,troll));
//    //   assert (whole in collectOutsideAvoiding(soup0,troll));
//     }
//
// // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // //
//
//
//
//    assert forall whole <- collectOutsideAvoiding(soup1,pivot)  ::
//       exists part <- soup1 ::  (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll)));
//
//
//
//    assert forall whole <- collectOutsideAvoiding(soup1,pivot)  ::
//       exists part <- soup1 | (part == widnesSeed(whole,soup1,troll)) ::
//           (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll)));
//
//    assert forall part <- collectOutsideAvoiding(soup0,pivot)  ::
//       exists sub <- soup0 | (sub == widnesSeed(part,soup0,troll)) ::
//           (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)));
//
// //
// // assert forall whole <- collectOutsideAvoiding(soup1,pivot) ::
// //          exists part <- soup1 | part == widnesSeed(whole,soup1,troll) ::
// //            exists sub <- soup0 |
// //               assert flatten(soup0) >= flatten(soup1);
// //               // assert part in soup1;
// //               // assert part in flatten(soup1);
// //               // assert part in flatten(soup0);
// //               PART_SOUP_SOUP(part,soup0,soup1);
// //               assert (part in flatten(soup0));
// // //            assert (part in collectOutsideAvoiding(soup1,troll));
// //               sub == widnesSeed3(part,whole,soup0,soup1,troll) ::
// //              ( && (fromPartToWholeWithoutTheTroll(part,whole,troll))
// //                && (fromPartToWholeWithoutTheTroll(sub,part,troll)) )
// //                   ==> ( && (fromPartToWholeWithoutTheTroll(sub,part,troll))
// //                         && (whole in collectOutsideAvoiding(soup0,pivot)));
//
//
//
//
//
//
//

lemma ARCADIA(soup0 : Owner, soup1 : Owner, pivot : Object)
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()

   requires flatten(soup0) >= flatten(soup1)

///  requires trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot)

   ensures collectOutsideAvoidingFrom(soup0,soup1,pivot) >= collectOutsideAvoidingFrom(soup0,soup1,pivot)

{}


//
//
//
//
//
// //ARCADIA
// //the thing with HEBDEN_BRIDGE is this should work out
// //provided that forall part <- soup1 :: exists sub <- soup0 ::
// //(fromPartToWholeWithoutTheTroll(sub,part,troll))
// //see alsp PART_SOUP_TROLL or siomeuch
//
// assert trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot);
//
//
// assert forall whole <- collectOutsideAvoiding(soup1,pivot) ::
//          exists part <- soup1 | part == widnesSeed(whole,soup1,troll) ::
//            exists sub <- soup0 ::
// //               assert flatten(soup0) >= flatten(soup1);
// //               // assert part in soup1;
// //               // assert part in flatten(soup1);
// //               // assert part in flatten(soup0);
// //               PART_SOUP_SOUP(part,soup0,soup1);
// //               assert (part in flatten(soup0));
// //               var place := true;
// // //            assert (part in collectOutsideAvoiding(soup1,troll));
//           (fromPartToWholeWithoutTheTroll(sub,part,troll))
//         ;
//
//               // (sub == widnesSeed3(part,whole,soup0,soup1,troll))
//               // ;
//
//
//
//             //   ::
//             //  ( && (fromPartToWholeWithoutTheTroll(part,whole,troll))
//             //    && (fromPartToWholeWithoutTheTroll(sub,part,troll)) )
//             //       ==> ( && (fromPartToWholeWithoutTheTroll(sub,part,troll))
//             //             && (whole in collectOutsideAvoiding(soup0,pivot))
//
//
//
//
//
//
//
//
//
// //
// //    assert forall part <- soup1, whole <- collectOutsideAvoiding(soup1,pivot)
// //           | (part == widnesSeed2(whole,soup1,troll)) ::
// //           (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll)));
//
//
// //
// //    assert forall sub <- soup0, part <- soup1, whole <- flatten(soup1) |
// //           && (part == widnesSeed2(whole,soup1,troll))
// //           && (fromPartToWholeWithoutTheTroll(part,whole,troll))
// //           && (sub  == widnesSeed2(whole,soup0,troll))
// //           && (fromPartToWholeWithoutTheTroll(sub,part,troll))
// //           && (outside(whole,troll))
// //           :: fromPartToWholeWithoutTheTroll(sub,whole,troll);
//
//
//   //  assert forall whole <- collectOutsideAvoiding(soup1,pivot)  ::
//   //     exists part <- soup1 | (part == widnesSeed2(whole,soup1,troll)) ::
//   //         (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll)));
//
//
//  forall r <- collectOutsideAvoiding(soup1,pivot)
//     ensures ( r in collectOutsideAvoiding(soup0,pivot) )
//     {
//
//       assert r in flatten(soup1);
//       assert r in flatten(soup0);
//       assert outside(r,pivot);
//
//       assert trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot);
//
//       forall seed1 <- soup1
//          ensures ( fromPartToWholeWithoutTheTroll(seed0,r,troll) )
//            {
//              assert fromPartToWholeWithoutTheTroll(seed1,r,troll);
//              assert fromPartToWholeWithoutTheTroll(seed0,seed1,troll);
//              FUKU(seed0,seed1,r,troll);
//              assert fromPartToWholeWithoutTheTroll(seed0,r,troll);
//            }
//     }
//
//
//
// assert   forall r <- collectOutsideAvoiding(soup1,pivot) ::  r in collectOutsideAvoiding(soup0,pivot);
//
// return;
//
//
// // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // //
//
//
// }




//
//
//
// //
// //
// //
// //
// //
// //
// //
// //
// //
// //   forall whole  <- collectOutsideAvoiding(soup1,pivot)  ensures
// //     (  (whole in collectObjectOutsideAvoiding(part,pivot))
// //       <==>
// //       (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(whole,troll))))
// //       {
// //       WARRINGTON(soup1,pivot);
// //       }
// //
// //
// // assert forall r <- collectOutsideAvoiding(soup1,pivot) ::  r in collectOutsideAvoiding(soup0,pivot);
// // assert collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot);
// //
// //
// //
// //
//

//

//

//
//
//
//
//
// // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // // //
//
//  forall  sub <- soup0, part <- soup1, whole <- part.AMFO |
//    && (whole in collectOutsideAvoiding(soup1,pivot) )
//    && (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)))
//    ensures  (  whole in collectOutsideAvoiding(soup0,pivot)  )
//     {}
//
//
//
//
//
//  forall whole <- collectOutsideAvoiding(soup1,pivot),  sub <- soup0, part <- soup1 |
//    && (whole in part.AMFO)
//    && (fromPartToWholeWithoutTheTroll(sub,part,troll) && (outside(part,troll)))
//    ensures  (  whole in collectOutsideAvoiding(soup0,pivot)  )
//     {}
//
//
//
//
//  forall whole <- collectOutsideAvoiding(soup1,pivot) |
//    (exists part <- soup1 | (whole in part.AMFO) && (outside(part,troll)) ::
//      (exists sub <- soup0 :: (fromPartToWholeWithoutTheTroll(sub,part,troll)) ))
//    ensures  (  whole in collectOutsideAvoiding(soup0,pivot)  )
//     {}
//
//
//
//
//
//
// assert forall whole <- collectOutsideAvoiding(soup1,pivot) ::
//    exists part <- soup1 :: (fromPartToWholeWithoutTheTroll(part,whole,troll) );
//
// assert forall whole <- collectOutsideAvoiding(soup1,pivot) ::
//    exists part <- soup1 :: (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(part,troll)) );
//
//  assert forall whole <- collectOutsideAvoiding(soup1,pivot) ::
//    exists part <- soup1 | (fromPartToWholeWithoutTheTroll(part,whole,troll) && (outside(part,troll)) ) ::
//      (exists sub <- soup0 :: (fromPartToWholeWithoutTheTroll(sub,part,troll)) );
//
//
//    forall whole <- collectOutsideAvoiding(soup1,pivot)
//     ensures  whole in collectOutsideAvoiding(soup0,pivot)
//      {
//      }
//
// }


predicate  requires_unhacked_trollsBetterMindTheirOwnfFuckingBusiness(soup0 : Owner, soup1 : Owner, troll : Object)
  requires troll.Ready()
  requires forall o <- flatten(soup0) :: o.Ready()
  requires forall o <- flatten(soup1) :: o.Ready()
  requires flatten(soup0) >= flatten(soup1)
{
 forall seed1 <- soup1 :: exists seed0 <- soup0 :: fromPartToWholeWithoutTheTroll(seed0,seed1,troll)
}



predicate trollsBetterMindTheirOwnfFuckingBusiness(soup0 : Owner, soup1 : Owner, troll : Object)
{
   assume forall o <- flatten(soup0) :: o.Ready();
   assume forall o <- flatten(soup1) :: o.Ready();
   assume flatten(soup0) >= flatten(soup1);
 forall seed1 <- soup1 :: exists seed0 <- soup0 :: fromPartToWholeWithoutTheTroll(seed0,seed1,troll)
}

lemma HXBDXN_BRXDGE(soup0 : Owner, soup1 : Owner, pivot : Object)
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()

  requires flatten(soup0) >= flatten(soup1)

  requires trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,pivot)

 ////TROLLHOLE   requires forall r <- collectOutsideAvoiding(soup1,pivot) :: strictlyInside(r,pivot) || not(inside(pivot,r))
////TROLLHOLE     requires forall r <- collectOutsideAvoiding(soup1,pivot) ::  not(inside(pivot,r))

   ensures forall r <- collectOutsideAvoiding(soup1,pivot) ::  r in collectOutsideAvoiding(soup0,pivot)
   ensures collectOutsideAvoiding(soup0,pivot) >= collectOutsideAvoiding(soup1,pivot)
   {
 assert forall r <- collectOutsideAvoiding(soup1,pivot) :: not(strictlyInside(r,pivot));  //TROLLHOLE

    assert flatten(soup0) >= flatten(soup1);

    assert forall seed1 <- soup1 :: exists seed0 <- soup0 :: inside(seed0,seed1);

    assert forall r <- flatten(soup1) ::
       forall seed1 <- soup1 | inside(seed1,r) ::
          exists seed0 <- soup0 | inside(seed0,seed1) :: inside(seed0,r);

    assert forall r <- flatten(soup1), seed1 <- soup1 | inside(seed1,r) ::
      exists seed0 <- soup0 | inside(seed0,seed1) :: inside(seed0,r);

    var troll := pivot;
    forall whole <- flatten(soup1), part <- soup1 |
                    && (whole in collectOutsideAvoiding(soup1,troll))
                    && (inside(part,whole))
                    && (part == widnesSeed(whole,soup1,troll))
//                    && (fromPartToWholeWithoutTheTroll(part,whole,troll))
                    && (outside(whole,troll))
      ensures (exists sub <- soup0 ::fromPartToWholeWithoutTheTroll(sub,whole,troll))
      ensures (whole in collectOutsideAvoiding(soup0,troll))
         {
          assert part in soup1;
WARRINGTON(soup1,troll);
assert whole in collectOutsideAvoiding(soup1,troll);
WIDNES(whole,soup1,troll);
   assert exists o <- soup1 :: whole in collectObjectOutsideAvoiding(o,troll);
   assert whole in (set o <- soup1, ooo <- collectObjectOutsideAvoiding(o,troll) :: ooo);
   assert exists o <- soup1 :: fromPartToWholeWithoutTheTroll(o,whole,troll);
   ghost var seed := widnesSeed(whole,soup1,troll);

assert fromPartToWholeWithoutTheTroll(part,whole,troll) && outside(whole,troll);  //FOO!?
assert outside(whole,troll);

//seed0 is sub!!
//          assert exists seed0 <- soup0 | inside(seed0,part) :: inside(seed0,whole);
 //        assert exists sub   <- soup0 | inside(sub,part)   :: inside(sub,whole) && (sub != pivot);  //ERR
/// un       assert exists sub <- soup0   | inside(sub,whole)  :: fromPartToWholeWithoutTheTroll(sub,whole,troll) && outside(whole,troll);
  //          var sub :| (sub in soup0) && inside(sub,part) && inside(sub,whole) && (sub != pivot);
///whole in collectOutsideAvoiding(soup,troll)


//with widnesSeed:
// Inside widnesSeed(part,soup0,troll)
// Could not prove: whole in collectOutsideAvoiding(soup,troll)

//with widnessSeed2
// Inside widnesSeed2(part,soup0,troll)
// Could not prove: exists seep <- soup :: fromPartToWholeWithoutTheTroll(seep,whole,troll)

//with widnessSeed3
//similar
//Inside widnesSeed3(part,whole,soup0,soup1,troll)
//Could not prove: exists schlub <- soup0 :: fromPartToWholeWithoutTheTroll(schlub,part,troll)

//13 Nov 2026 kjx thinks there are two optionms to make this work (andwill try BOTH of them
//1.  requires forall part <- soup1 :: exists sub <- soup0 :: fromPartToWholeWithoutTheTroll(sub,part,troll))
//   aka      trollsBetterMindTheirOwnFFuckingBusiness(soup0,soup1,troll )
//2.  uses collectOutsideAvoidingFrom so e.g.


assert part in soup1;
assert part in flatten(soup1);
assert part in flatten(soup0);

  // assert exists sub <- soup0 :: sub == widnesSeed2(part,soup0,troll);
  // var sub := widnesSeed2(part,soup0,troll);
  assert exists sub <- soup0 :: sub == widnesSeed3(part,whole,soup0,soup1,troll);
  var sub := widnesSeed3(part,whole,soup0,soup1,troll);
   assert fromPartToWholeWithoutTheTroll(sub,whole,troll);
   assert sub.Ready();
   assert part.Ready();
   assert whole.Ready();
   assert troll.Ready();
   assert inside(sub,part);
   assert fromPartToWholeWithoutTheTroll(part,whole,troll);
//   assert strictlyInside(whole,troll) || not(inside(troll,whole));
  //  HARTLEPOOL(sub,part,whole,troll);   //needs inside(seed0,seed1)

    WARRINGTON3(sub,whole,troll);
    assert whole in collectObjectOutsideAvoiding(sub,troll);

    assert whole in collectOutsideAvoiding(soup0,troll);
            }

assert forall whole <- flatten(soup1), part <- soup1 |
                    && (whole in collectOutsideAvoiding(soup1,troll))
                    && (inside(part,whole))
                    && (fromPartToWholeWithoutTheTroll(part,whole,troll))
                    && (outside(whole,troll))
      :: (whole in collectOutsideAvoiding(soup0,troll));


assert forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1 |
                    && (inside(part,whole))
                    && (fromPartToWholeWithoutTheTroll(part,whole,troll))
                    && (outside(whole,troll))
      :: (whole in collectOutsideAvoiding(soup0,troll));

assert forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1 |
                  && (fromPartToWholeWithoutTheTroll(part,whole,troll))
      :: (whole in collectOutsideAvoiding(soup0,troll));



forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1 |
                && (part == widnesSeed(whole,soup1,troll))
              ensures (fromPartToWholeWithoutTheTroll(part,whole,troll))
            {

            WIDNES(whole,soup1,troll);
            WARRINGTON(soup1,troll);
            assert whole in collectOutsideAvoiding(soup1,troll);
            //assert exists seed1 <- soup1 :: fromPartToWholeWithoutTheTroll(part,whole,troll) && outside(whole,troll);
            ghost var seed1 := widnesSeed(whole,soup1,troll);
            assert fromPartToWholeWithoutTheTroll(seed1,whole,troll) && outside(whole,troll);
            }

assert forall whole <- collectOutsideAvoiding(soup1,troll) ::
         fromPartToWholeWithoutTheTroll(  widnesSeed(whole,soup1,troll)  ,whole,troll);


//
// forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1 ensures
//                  (fromPartToWholeWithoutTheTroll(part,whole,troll))
//  {
// WARRINGTON(soup1,troll);
// assert whole in collectOutsideAvoiding(soup1,troll);
// assert exists seed1 <- soup1 :: fromPartToWholeWithoutTheTroll(part,whole,troll) && outside(whole,troll);
//  }

assert forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1 |
                && (part == widnesSeed(whole,soup1,troll)) ::
                 (fromPartToWholeWithoutTheTroll(part,whole,troll));

assert forall whole <- collectOutsideAvoiding(soup1,troll), part <- soup1|
                && (part == widnesSeed(whole,soup1,troll))::
                 (whole in collectOutsideAvoiding(soup0,troll));


assert forall whole <- collectOutsideAvoiding(soup1,troll) ::
                 (whole in collectOutsideAvoiding(soup0,troll));


   }


















lemma PUDSEY(soup0 : Owner, soup1 : Owner, pivot : Object)
  // this isn't going to do what you think it does...
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires pivot.Ready()
   requires flatten(soup0) >= flatten(soup1)

    ensures forall r <- flatten(soup1) :: exists seed1 <- soup1 :: inside(seed1,r)
    ensures forall r <- flatten(soup1) :: exists seed0 <- soup0 :: inside(seed0,r)
{}


//  fromPartToWholeWithoutTheTroll(seed1,r,pivot) ==> fromPartToWholeWithoutTheTroll(seed0,r,pivot) ;


lemma {:verify false} XXXHARTLEPOOL(sub : Object, part : Object, whole : Object, troll : Object)
//extends fromPartToWholeWithoutTheTroll(part,whole,troll down to sub


   requires sub.Ready()
   requires part.Ready()
   requires whole.Ready()
   requires troll.Ready()

  requires sub != troll //TROLLHOLE

   requires inside(sub,part)

   requires fromPartToWholeWithoutTheTroll(part,whole,troll)
 ////TROLLHOLE   requires strictlyInside(whole,troll) || not(inside(troll,whole))   //CAN I REALLY GET  THIS?????
       ///answer: yes cis when cloning (at least)  while stringt isnclude troll
////TROLLHOLE ??   requires not(inside(troll,sub))   //apprently not needed? HYAY - so you've said not instirr troll whole?

    ensures fromPartToWholeWithoutTheTroll(sub,whole,troll)
//    ensures whole in collectObjectOutsideAvoiding(sub,troll)

{}
// {
//   assert fromPartToWholeWithoutTheTroll(part,whole,troll);
//   assert part != troll;
//   assert whole != troll;
//   assert inside(part,whole);
//   assert inside(sub,part);
//   transitiveInside(sub,part,whole);
//   assert inside(sub,whole);
//
//   if (inside(whole,troll))
//    {
//     FUCKED_Inside_to_Strictly(whole,troll);
//     assert strictlyInside(whole,troll);
//    }
//    else
//    {
//     assert not(inside(whole,troll));
// //TROLLHOLE   assert not(inside(troll,sub));
//
//     }
//
//
//     assert inside(part,whole);
//     assert whole != troll;
// ////TROLLHOLE      assert strictlyInside(whole,troll) || not(inside(troll,whole));
//   ThreeBillyGoatsGruff(sub,whole,troll);
// assert fromPartToWholeWithoutTheTroll(sub,whole,troll);
// }



//   assert (|| (part == whole)
//           || (exists x <- part.owner :: fromPartToWholeWithoutTheTroll(x, whole, troll)));
//
//   if (sub == part) {
//       assert fromPartToWholeWithoutTheTroll(part, whole, troll);
//       assert fromPartToWholeWithoutTheTroll(sub,  whole, troll);
//       return;
//       }
//
//   FUCKED_Inside_to_Strictly(sub.part);
//   assert strictlyInside(sub,part);
//   assert inside(sub,whole);
//
//     assert (exists x <- part.owner :: fromPartToWholeWithoutTheTroll(x, whole, troll));
//     var x :| (x in part.owner) && fromPartToWholeWithoutTheTroll(x, whole, troll);
//     HARTLEPOOL(x,part,);






























    //  exists seed1 <- soup1 ::  exists seed0 <- soup0 ::
    //     fromPartToWholeWithoutTheTroll(seed1,r,pivot) ==> fromPartToWholeWithoutTheTroll(seed0,r,pivot);



//       WARRINGTON(soup1,pivot);
//
//       assert forall seed <- soup1 ::
//               forall r <- seed.AMFO ::
//                 (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) <==> (r in collectObjectOutsideAvoiding(seed,pivot));
//
//       assert forall r <- flatten(soup1) :: exists seed <- flatten(soup1) | (r in seed.AMFO) ::
//                 (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) <==> (r in collectObjectOutsideAvoiding(seed,pivot));
//
//       assert forall seed1 <- soup1, r <- collectObjectOutsideAvoiding(seed1,pivot) ::
//         fromPartToWholeWithoutTheTroll(seed1,r,pivot) && outside(r,pivot);
//
//       assert flatten(soup0) >= soup1;
//
//       assert forall seed1 <- soup1 :: seed1 in flatten(soup0);
//
//       assert forall seed <- (soup1), r <- seed.AMFO ::
//              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) <==> (r in collectObjectOutsideAvoiding(seed,pivot));










lemma WARRINGTON0(soup : Owner, pivot : Object, nuts : Owner)
      //from  fromPartToWholeWithoutTheTroll to collectOutsideAvoiding
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
   requires forall o <- flatten(nuts) :: o.Ready()
   requires flatten(nuts) >= flatten(soup)
   requires forall seed <- soup ::
            forall r <- seed.AMFO ::
              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) ==> (r in collectOutsideAvoiding(soup,pivot))
    ensures forall r <- flatten(soup) :: exists seed <- soup ::
              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) ==> (r in collectOutsideAvoiding(soup,pivot))
    ensures forall r <- flatten(soup) :: exists seed <- flatten(nuts) ::
              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) ==> (r in collectOutsideAvoiding(soup,pivot))
    // ensures forall r <- flatten(soup) :: exists seed <- flatten(nuts) ::
    //           (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) ==> (r in collectOutsideAvoiding(flatten(nuts), pivot))
   {}

lemma WARRINGTON(soup : Owner, pivot : Object)
 //collectObjectOutsideAvoiding(seed,pivot) :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()
    ensures forall r <- collectOutsideAvoiding(soup,pivot) ::
               exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
    ensures forall seed <- soup ::
            forall r <- seed.AMFO ::
              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) <==> (r in collectObjectOutsideAvoiding(seed,pivot))
    ensures forall seed <- soup ::
            forall r <- seed.AMFO ::
              (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot)) ==> (r in collectOutsideAvoiding(soup,pivot))
  {
    forall seed <- soup
      ensures forall r <- collectObjectOutsideAvoiding(seed,pivot) :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
      ensures forall r <- seed.AMFO :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))   ==> (r in collectOutsideAvoiding(soup,pivot))
      ensures forall r <- seed.AMFO :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))  <==> (r in collectObjectOutsideAvoiding(seed,pivot) )
    {
      WARRINGTON2(seed,pivot);
    }
  }


lemma WARRINGTON2(seed : Object, pivot : Object)
  decreases seed.AMFO, 5
   requires seed.Ready()
   requires pivot.Ready()
    ensures collectObjectOutsideAvoiding(seed,pivot) <= seed.AMFO
    ensures forall r <- collectObjectOutsideAvoiding(seed,pivot)
       :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
    ensures forall r <- seed.AMFO :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))  <==> (r in collectObjectOutsideAvoiding(seed,pivot) )
{
    forall r <- collectObjectOutsideAvoiding(seed,pivot)
      ensures (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
      {
        WARRINGTON3(seed,r,pivot);
      }
    forall r <- seed.AMFO
      ensures (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))  <==> (r in collectObjectOutsideAvoiding(seed,pivot) )
      {
        WARRINGTON3(seed,r,pivot);
      }
}

lemma WARRINGTON3(seed : Object, owner : Object, pivot : Object)
  decreases seed.AMFO, 4
   requires seed.Ready()
   requires owner.Ready()
   requires pivot.Ready()
    ensures collectObjectOutsideAvoiding(seed,pivot) <= seed.AMFO
    ensures owner in collectObjectOutsideAvoiding(seed,pivot)
                    <==> (fromPartToWholeWithoutTheTroll(seed,owner,pivot)  && outside(owner,pivot))
{
    RUNCORN3(seed,owner,pivot);
    assert collectObjectOwnerAvoiding(seed,pivot) <= seed.AMFO;
    assert owner in collectObjectOwnerAvoiding(seed,pivot) <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot);

    if (not(fromPartToWholeWithoutTheTroll(seed,owner,pivot)))
      {
        assert owner !in  collectObjectOwnerAvoiding(seed,pivot);
        LIZ_TRUZZZZZ(seed,pivot);
        assert owner !in  collectObjectOutsideAvoiding(seed,pivot);
        return;
      }

    assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);
    assert owner in collectObjectOwnerAvoiding(seed,pivot);

    if (outside(owner,pivot))
      {
        assert    (owner in collectObjectOutsideAvoiding(seed,pivot));
      } else {
        assert inside(owner,pivot);
        assert forall  r <- collectObjectOutsideAvoiding(seed,pivot) :: outside(r,pivot);
        assert not(owner in collectObjectOutsideAvoiding(seed,pivot));
      }
}



lemma  WOLVERHAMPTON(soup : Owner, pivot : Object)
  decreases allAMFOs(soup), 2
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()

    // ensures forall r <- flownerOutsideTroll(soup,pivot) :: outside(r,pivot)
    // ensures forall r <- flownerOutsideTroll(soup,pivot) ::
    //    exists seed <- soup :: fromPartToWholeWithoutTheTroll(seed,r,pivot)
    ensures forall r <- flatten(soup) ::
       (r in flownerOutsideTroll(soup,pivot)) <==>
          exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))

    //  ensures forall r <- flatten(soup) ::
    //    (r in collectOutsideAvoiding(soup,pivot)) <==>
    //       exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))

    //  ensures forall r <- flatten(soup) ::
    //    (r in flownerOutsideAvoiding(soup,pivot)) <==>
    //       exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))

    //  ensures forall r <- flatten(soup) ::
    //    (r in flownerOutsideAvoidingAlt(soup,pivot)) <==>
    //       exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))

    //  ensures forall r <- flatten(soup) ::
    //    (r in flownerExceptPivot(soup,pivot)) <==>
    //       exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))


    ensures forall r <- flownerOutsideTroll(soup,pivot) ::
          exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
{

// forall r <- flatten(soup) ensures (
//        (r in collectOutsideAvoiding(soup,pivot)) <==>
//           exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
//       )  {}

  // { if (outside(r,pivot)) then (i
      //   else if (o == pivot) then ({})
      //     else (collectOutsideAvoiding(o.owner,pivot)) }
      // }
}

lemma PART_SOUP_SOUP(part : Object, soup0 : Owner, soup1 : Owner)
   requires part.Ready()
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()
   requires flatten(soup0) >= flatten(soup1)
   requires part in soup1
    ensures part in flatten(soup0)
{}

lemma {:verify false} XXXPART_SOUP_TROLL(part : Object, soup0 : Owner, soup1 : Owner, whole : Object, troll : Object)
   requires part.Ready()
   requires whole.Ready()
   requires troll.Ready()
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()

   requires flatten(soup0) >= flatten(soup1)


   requires troll in flatten(soup1)
   //was requires troll !in flatten(soup0) - flatten(soup1)
   requires part in soup0
   requires whole in flatten(soup1)
   requires inside(part,whole)

   requires whole in collectOutsideAvoiding(soup0,troll)
   requires part ==  widnesSeed(whole,soup0,troll)

    ensures fromPartToWholeWithoutTheTroll(part,whole,troll)
    ensures trollsBetterMindTheirOwnfFuckingBusiness(soup0,soup1,troll)

    ensures troll in flatten(soup1) ==> troll in flatten(soup0)
    ensures troll in (flatten(soup0) - flatten(soup1)) ==> troll !in flatten(soup1)

    ensures troll !in  flatten(soup1) ==>
//       forall seed1 <- soup1, o <- seed1.AMFO :: fromPartToWholeWithoutTheTroll(seed1,o,troll)
         (forall o <- flatten(soup1) :: exists seed1 <- soup1 | o in seed1.AMFO ::

            inside(seed1,o))
{
  //this is stupid god knows what I was doin'
  // assert forall o <- flatten(soup1) ::
  //    exists seed1 <- soup1 :: fromPartToWholeWithoutTheTroll(seed1,whole,troll);

  assert part in soup0;
  assert part != troll;

  assert forall o <- part.owner :: o in flatten(soup0);

}


lemma PARTY_PARTY(part : Object, soup0 : Owner, soup1 : Owner, whole : Object, troll : Object)
//if the pivot isn't in soup1, then there isn't anything beyond it in soup1
//this version verifiees 11nov 2026
   requires part.Ready()
   requires whole.Ready()
   requires troll.Ready()
   requires forall o <- flatten(soup0) :: o.Ready()
   requires forall o <- flatten(soup1) :: o.Ready()

   requires inside(part,whole)  //should this be here???
   requires flatten(soup0) >= flatten(soup1)

   requires troll !in flatten(soup1)

  //  ensures collectStrictlyInside(soup1,troll) == {}
    ensures collectBeyondPivot(soup1,troll) == {}
//    ensures collectOwnerAvoiding(soup1,troll) == flatten(soup1)
   {
      assert forall o <- flatten(soup1) ::
        exists seed1 <- soup1 | o in seed1.AMFO :: o in flatten(soup1);

        assert troll !in flatten(soup1);

      assert forall o <- flatten(soup1) ::
        exists seed1 <- soup1 | o in seed1.AMFO :: o != troll;

      assert forall x <- flatten(soup1) ::
         (assume x.Ready(); x.ExtraReady();
         (x.AMFO <= flatten({x})));

      assert forall o <- flatten(soup1) ::
        exists seed1 <- soup1 :: o in seed1.AMFO;

      // assert forall o <- flatten(soup1) ::
      //   exists seed1 <- soup1 |  o in seed1.AMFO ::
      //    (assume o.Ready(); o.ExtraReady();
      //     assume seed1.Ready(); seed1.ExtraReady();
      //        fromPartToWholeWithoutTheTroll(seed1,o,troll));

   }

//
//
//
// predicate boundsReallyAreFuckingOK(oo : Owner, bb : Bound, pivot : Object)
//   {
//       assume AllReady(flatten(oo));
//       assume AllReady(flatten(bb));
//       assume pivot.Ready();
//       assume pivot.Ready();
//       assume pivot.Ready();
//       var foo := flownerSplit(oo,pivot);
//       var bar := flownerSplit(bb,pivot);
//         && split01(foo,bar)
//   }


predicate wigan(oo : Owner, bb : Bound, pivot : Object)
  {
      assume AllReady(flatten(oo));
      assume AllReady(flatten(bb));
      assume pivot.Ready();


//now I've no idea if this is hte right approach or not!
//ironically "(collectOutsideAvoiding(oo,pivot) >= collectOutsideAvoiding(bb,pivot))"
//may well turn out ot be the best thing here for cmoparisons...?????????

//argh my heads hurt

      && (flatten(oo) >= flatten(bb)) //see collectOutsideAvoidingFrom  //almost certtianly WRONG
      && (collectStrictlyInside(oo,pivot) >= collectStrictlyInside(bb,pivot))   //nope?   nope nope nope???
      && (collectOutsideAvoidingFrom(oo,bb,pivot) >= collectOutsideAvoidingFrom(bb,bb,pivot)) //should be easiest
      && (collectBeyondPivot(oo,pivot) >= collectBeyondPivot(bb,pivot))         //
  }



predicate ifIfsAndAndsWerePotsAndPans(soup0  : Owner, soup1 : Owner, troll : Object)
 ///umm?
      requires AllReady(flatten(soup0))   //or move all three inside as assumes
      requires AllReady(flatten(soup1))
      requires troll.Ready()
 {
   forall seed1 <- soup1, whole1 <- flatten(soup1) |
     fromPartToWholeWithoutTheTroll(seed1,whole1,troll) ::
         exists seed0 <- soup0 :: fromPartToWholeWithoutTheTroll(seed0,whole1,troll)
 }  //doesn't this do StrictlyInside AND OutsideAVoiding at the samne time?????


ghost function widnesSeed(whole : Object, soup : Owner, troll : Object) : (seed : Object)
// returns a new "seed" within the
/// should that be "seed" or falatten "seed"
  requires whole.Ready()
  requires forall s <- soup :: s.Ready()
  requires troll.Ready()
  requires whole in collectOutsideAvoiding(soup,troll)
   ensures seed in soup
   ensures whole in collectObjectOutsideAvoiding(seed,troll)
   ensures inside(seed,whole)
 {
    assert exists seed <- soup ::  whole in collectObjectOutsideAvoiding(seed,troll);
    var seed :| (seed in soup) && (whole in collectObjectOutsideAvoiding(seed,troll));
    seed
 }



ghost function widnesSeed2(whole : Object, soup : Owner, troll : Object) : (seed : Object)
// ?
/// should that be "seed" or falatten "seed"
  requires whole.Ready()
  requires forall s <- soup :: s.Ready()
  requires troll.Ready()
//  requires whole in collectOutsideAvoiding(soup,troll)
  requires exists seep <- soup :: fromPartToWholeWithoutTheTroll(seep,whole,troll)
   ensures seed in soup
   ensures fromPartToWholeWithoutTheTroll(seed,whole,troll)
 //  ensures whole in collectObjectOutsideAvoiding(seed,troll)
   ensures inside(seed,whole)
 {
    assert exists seep <- soup :: fromPartToWholeWithoutTheTroll(seep,whole,troll);
    var seed :| (seed in soup) && fromPartToWholeWithoutTheTroll(seed,whole,troll);
    seed
 }



ghost function widnesSeed3(part : Object, whole : Object, soup0 : Owner, soup1 : Owner, troll : Object) : (sub : Object)
// ?
/// should that be "seed" or falatten "seed"
  requires part.Ready()
  requires whole.Ready()
  requires forall s <- soup0 :: s.Ready()
  requires forall s <- soup1 :: s.Ready()
  requires troll.Ready()

  requires flatten(soup0) >= flatten(soup1)
  requires whole in collectOutsideAvoiding(soup1,troll)
  requires part in soup1
  requires fromPartToWholeWithoutTheTroll(part,whole,troll)
  requires exists schlub <- soup0 :: fromPartToWholeWithoutTheTroll(schlub,part,troll)
   ensures fromPartToWholeWithoutTheTroll(sub,whole,troll)
 //  ensures whole in collectObjectOutsideAvoiding(sub,troll)
   ensures inside(sub,whole)
 {
    assert fromPartToWholeWithoutTheTroll(part,whole,troll);
    assert exists seep <- soup0 :: fromPartToWholeWithoutTheTroll(seep,part,troll);
    var seed :| (seed in soup0) && fromPartToWholeWithoutTheTroll(seed,part,troll);
    FUKU(seed,part,whole,troll);
    assert fromPartToWholeWithoutTheTroll(seed,whole,troll);
    seed
 }





lemma WIDNES(whole : Object, soup : Owner, troll : Object)
//needs a fixed verson or somtehign so tha tthe "part" comes out
//or that it cna be put in here...
//buyt WIHTOUT calling fromPartToWholeWithoutTheTroll becuase that
//what the guck we're rrtying to establish!!!
  requires whole.Ready()
  requires forall s <- soup :: s.Ready()
  requires troll.Ready()

  requires whole in collectOutsideAvoiding(soup,troll)
   ensures exists seed <- soup :: whole in collectObjectOutsideAvoiding(seed,troll)
   ensures whole in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,troll) :: ooo)
   ensures exists seed <- soup :: fromPartToWholeWithoutTheTroll(seed,whole,troll)
   ensures outside(whole,troll)
   ensures var seed := widnesSeed(whole,soup,troll);  whole in collectObjectOutsideAvoiding(seed,troll)
//   ensures exists part <- soup:: fromPartToWholeWithoutTheTroll(part,whole,troll)
{
  assert whole in collectOutsideAvoiding(soup,troll);
  assert exists seed <- soup :: whole in collectObjectOutsideAvoiding(seed,troll);
  var seed :| (seed in soup) &&  (whole in collectObjectOutsideAvoiding(seed,troll));
  assert whole in collectObjectOutsideAvoiding(seed,troll);
  WARRINGTON3(seed,whole,troll);
  assert fromPartToWholeWithoutTheTroll(seed,whole,troll)  && outside(whole,troll);

  // assert  collectOutsideAvoiding(soup,troll) ==
  //             (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,troll) :: ooo);
  // assert whole in (set seed <- soup, ooo <- collectObjectOutsideAvoiding(seed,troll) :: ooo);
  // assert exists seed <- soup :: whole in collectObjectOutsideAvoiding(seed,troll);

}




lemma SUNDERLAND(soup : Owner, pivot : Object)
///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
   decreases allAMFOs(soup), 2
   requires forall o <- flatten(soup) :: o.Ready()
    ensures forall r <- flownerOutsideTroll(soup,pivot) :: outside(r,pivot)
    ensures forall r <- flownerOutsideTroll(soup,pivot) :: r in flatten(soup)
    ensures forall r <- flownerOutsideTroll(soup,pivot) ::
       exists s <- soup :: fromPartToWholeWithoutTheTroll(s,r,pivot)

    ensures forall r <- (soup), owner <- r.AMFO ::
       (//assume AllReady(flatten(soup)) && pivot.Ready();
        fromPartToWholeWithoutTheTroll(r,owner,pivot) && outside(owner,pivot)
            ==> owner in flownerOutsideTroll(soup,pivot))

    ensures forall r <- (soup), owner <- r.AMFO ::
       (fromPartToWholeWithoutTheTroll(r,owner,pivot))
            ==> owner in flownerOwnerTroll(soup,pivot)

  ensures flownerOutsideTroll(soup,pivot) <= flownerOwnerTroll(soup,pivot)

     {
//       assume AllReady(flatten(soup)) && pivot.Ready();
//       assume forall s <- flatten(soup) :: s.Ready() && pivot.Ready();
//
// forall r <- (soup), owner <- r.AMFO ensures
//        (assume AllReady(flatten(soup)) && pivot.Ready();
//         fromPartToWholeWithoutTheTroll(r,owner,pivot) && outside(owner,pivot)
//             ==> owner in flownerOutsideTroll(soup,pivot))
//       {
//         if (fromPartToWholeWithoutTheTroll(r,owner,pivot))
//            {
//               assert owner in flownerOwnerTroll(soup,pivot);
//
//               if (outside(owner,pivot))
//               {
//                 assert owner in flownerOutsideTroll(soup,pivot);
//               }
//            }
//       }
     }

//



//
// lemma collectOutsideAvoiding_TROLL(soup : Owner, pivot : Object)
// ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
//    decreases allAMFOs(soup), 2
//    requires forall o <- flatten(soup) :: o.Ready()
//     ensures forall r <- collectOutsideAvoiding(soup,pivot) :: outside(r,pivot)
//     ensures forall r <- collectOutsideAvoiding(soup,pivot) :: r in flatten(soup)
//     ensures forall r <- collectOutsideAvoiding(soup,pivot) ::
//        exists s <- soup :: fromPartToWholeWithoutTheTroll(s,r,pivot);
//
//     ensures forall r <- flatten(soup), owner <- r.AMFO ::
//         fromPartToWholeWithoutTheTroll(r,owner,pivot )
//          ==> r in collectOutsideAvoiding(soup,pivot);
//
//      {
//       assume forall s <- flatten(soup) :: s.Ready() && pivot.Ready();
//      }
// //
// lemma collectObjectOutsideAvoiding_TROLL(o : Object, pivot : Object) : (rv : set<Object>)
// ///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
//   decreases o.AMFO, 1
//    requires o.Ready()
//     ensures forall r <- rv :: outside(r,pivot)
//     ensures forall r <- rv :: r in o.AMFO
//     { if (outside(o,pivot)) then (o.AMFO)
//         else if (o == pivot) then ({})
//           else (collectOutsideAvoiding(o.owner,pivot)) }




lemma {:verify false} XXXGRIMSBY(soup : Owner, pivot : Object)
   decreases allAMFOs(soup), 2
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()

    ensures collectStrictlyInside(soup,pivot) + collectOutside(soup,pivot) + collectBeyondPivot(soup,pivot) == flatten(soup)
     {
      collectOutside_RESULT2(soup,pivot);
      LEMMA_collectBeyondPivot0(soup,pivot,collectBeyondPivot(soup, pivot));
        forall o <- flatten(soup)
          ensures (true)
//          ensures collectObjectStrictlyInside(o,pivot) + collectObjectOutside(o,pivot) + sh ortcutOnlyPivot({o},pivot) == argh(o)
    {
              assert exists s <- soup :: inside(s,o);
              if (strictlyInside(o,pivot)) { assert o in collectStrictlyInside(soup,pivot);  }
              if (outside(o,pivot))        { assert o in collectOutside(soup,pivot);  }
              if (inside(pivot,o) && (exists s <- soup :: inside(s,o)))  { assert o in collectBeyondPivot(soup,pivot); }
    }
}



lemma COLNE(soup : Owner, pivot : Object)
///inside owners plus outsideAVoiding owners gets all owners still avoiding the pivot
   decreases allAMFOs(soup), 2
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()

    ensures collectStrictlyInside(soup,pivot) + collectOutsideAvoiding(soup,pivot) == collectOwnerAvoiding(soup,pivot)
     {
      collectOutside_RESULT2(soup,pivot);
      collectStrictlyInside_RESULT(soup,pivot,collectStrictlyInside(soup,pivot));
      LIZ_TRUSSSSS(soup,pivot);

      assert pivot !in collectOwnerAvoiding(soup,pivot);

      forall owner <- collectOwnerAvoiding(soup,pivot)
          ensures (owner in collectStrictlyInside(soup,pivot)) != (owner in collectOutsideAvoiding(soup,pivot))
          {
             if (strictlyInside(owner,pivot)) {
                assert owner in collectStrictlyInside(soup,pivot);
             } else {
                assert outside(owner,pivot);
                NELSON(owner,soup,pivot);
                assert owner in collectOutsideAvoiding(soup,pivot);
             }
      }

forall x <- collectStrictlyInside(soup,pivot) ensures (x in collectOwnerAvoiding(soup,pivot))
  {

CREWE(soup,pivot);


//     assert x in flatten(soup);
//     assert strictlyInside(x,pivot);
//     assert exists seed <- soup :: inside(seed,x) && strictlyInside(x,pivot);
//     var seed : Object :| inside(seed,x) && strictlyInside(x,pivot);
//     assume seed.Ready();
//     transitiveStrictlyInside(seed,x,pivot);
//     assert strictlyInside(seed,pivot);
//     ThreeBillyGoatsGruff(seed,x,pivot);
//     assert fromPartToWholeWithoutTheTroll(seed,x,pivot);
//     RUNCORN(soup,pivot);
//     assert forall seed <- soup :: forall r <- seed.AMFO :: (
//        var tmp := 42;  RUNCORN2(seed,pivot);
//        fromPartToWholeWithoutTheTroll(seed,r,pivot) ==> (r in collectOwnerAvoiding(soup,pivot)));
//        assert seed.Ready(); assert pivot.Ready();
//     RUNCORN2(seed,pivot);
//     assert forall r <- seed.AMFO :: fromPartToWholeWithoutTheTroll(seed,r,pivot)  <==> (r in collectObjectOwnerAvoiding(seed,pivot));
//     RUNCORN3(seed,x,pivot);
//     assert fromPartToWholeWithoutTheTroll(seed,x,pivot) ==> (x in collectOwnerAvoiding(soup,pivot));  //ERR
//
//     assert x in collectOwnerAvoiding(soup,pivot);
  }

assert collectStrictlyInside(soup,pivot) <= collectOwnerAvoiding(soup,pivot);
SHEFFIELD(soup,pivot);
assert collectOutsideAvoiding(soup,pivot) <= collectOwnerAvoiding(soup,pivot);
assert forall owner <- collectOwnerAvoiding(soup,pivot) :: (owner in collectStrictlyInside(soup,pivot)) != (owner in collectOutsideAvoiding(soup,pivot));
assert forall owner <- (collectStrictlyInside(soup,pivot) + collectOutsideAvoiding(soup,pivot)) :: owner in collectOwnerAvoiding(soup,pivot);

     assert collectStrictlyInside(soup,pivot) + collectOutsideAvoiding(soup,pivot) == collectOwnerAvoiding(soup,pivot);

    // assert collectStrictlyInside(soup,pivot)  == (set owner <- collectOwnerAvoiding(soup,pivot) | strictlyInside(owner,pivot));
    // assert collectOutsideAvoiding(soup,pivot) == (set owner <- collectOwnerAvoiding(soup,pivot) | outside(owner,pivot));

     }


lemma NELSON(owner : Object, soup : Owner, pivot : Object)
   requires owner.Ready()
   requires forall seed <- soup :: seed.Ready()
   requires pivot.Ready()
   requires owner in collectOwnerAvoiding(soup,pivot)
   requires outside(owner,pivot)
    ensures owner in collectOutsideAvoiding(soup,pivot)
{
  // assert exists seed <- soup  :: (owner in seed.AMFO);
  // var seed :|  (seed in soup) && (owner in seed.AMFO);

  assert exists seed <- soup  :: (owner in collectObjectOwnerAvoiding(seed,pivot));
  var seed :|  (seed in soup) && (owner in collectObjectOwnerAvoiding(seed,pivot));


  assert owner in collectObjectOwnerAvoiding(seed,pivot);
  RUNCORN(soup,pivot);
  assert fromPartToWholeWithoutTheTroll(seed,owner,pivot);
  assert outside(owner,pivot);
  assert fromPartToWholeWithoutTheTroll(seed,owner,pivot) && outside(owner,pivot);
  WARRINGTON(soup,pivot);
  assert owner in collectObjectOutsideAvoiding(seed,pivot);
  assert owner in collectOutsideAvoiding(soup,pivot);
}




lemma HUDDERSFIELD(a : Owner, b : Owner, c : Owner, d :  Owner)
    requires a + b + c == d
     ensures a + (c + b) == d
{}

lemma  HALIFAX(soup : Owner, pivot : Object)
///gets all outside owners - avoiding the pivot and any owners reachabke ONLY through that.
//would this be better working on FlownerSplits?
   decreases allAMFOs(soup), 2
   requires forall o <- flatten(soup) :: o.Ready()
   requires pivot.Ready()

   ensures collectStrictlyInside(soup,pivot)
            + collectOutsideAvoiding(soup,pivot)
            + collectBeyondPivot(soup,pivot)
           == flatten(soup)

  ensures collectStrictlyInside(soup,pivot)
            + (collectBeyondPivot(soup,pivot) + collectOutsideAvoiding(soup,pivot))
           == flatten(soup)

   ensures collectStrictlyInside(soup,pivot) !! (collectOutsideAvoiding(soup,pivot) + collectBeyondPivot(soup,pivot))

     {
        COLNE(soup,pivot);
        assert collectStrictlyInside(soup,pivot) + collectOutsideAvoiding(soup,pivot) == collectOwnerAvoiding(soup,pivot);

        HULL(soup,pivot);
        assert (collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot)) == flatten(soup);

        SetPlus5( collectStrictlyInside(soup,pivot),
                  collectOutsideAvoiding(soup,pivot),
                  collectOwnerAvoiding(soup,pivot),
                  collectBeyondPivot(soup,pivot),
                  flatten(soup) );

       HUDDERSFIELD( collectStrictlyInside(soup,pivot),
                     collectOutsideAvoiding(soup,pivot),
                     collectBeyondPivot(soup,pivot),
                     flatten(soup) );

     }

lemma SetPlus5<T>(a : set<T>, b: set<T>, c : set<T>, d : set<T>, e : set<T>)
  requires a + b == c
  requires d + c == e
   ensures a + b + d == e
{}

///
/// axioms I've got wrt shortcuts & collecting...
///
//  GOOLE
///     ensures (collectBeyondPivot({o},pivot) + collectObjectOwnerAvoiding(o,pivot)) == o.AMFO
///
//  HULL
///   ensures (collectBeyondPivot(soup,pivot) + collectOwnerAvoiding(soup,pivot)) == flatten(soup)
///
//  SHEFFIELD
///  ensures collectOwnerAvoiding(soup,pivot) >= collectOutsideAvoiding(soup,pivot)
///
//  COLNE
///     ensures collectStrictlyInside(soup,pivot) + collectOutsideAvoiding(soup,pivot) == collectOwnerAvoiding(soup,pivot)
///
//  YBOIUNDEN
///    monotonicity of shit.
///
//  RUNCORN
/// owner in 3ofc(seed,pivot)
///                   <==> fromPartToWholeWithoutTheTroll(seed,owner,pivot)
///
//  WARRINGTON
///     ensures forall r <- seed.AMFO ::
///    (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
///       <==> (r in collectObjectOutsideAvoiding(seed,pivot) )
///
///
//  WOLVERHAMPTON
///      (r in collectOutsideAvoiding(soup,pivot)) <==>
///        exists seed <- soup :: (fromPartToWholeWithoutTheTroll(seed,r,pivot) && outside(r,pivot))
//
///
//  SUNDERLAND
///      ensures flownerOutsideTroll(soup,pivot) <= flownerOwnerTroll(soup,pivot)
///zz
//
///
///
//
///
///
//
///
///
//
///
///
//
///
///
//
///
///
//
///
///
//
///
///
//
///
///
// split01
///  coimbines two "splits"
///
//  GRIMSBY  (broken)
///   supposed to be inside + outside + pivot == flatten
///
// RORY_TORY
///  ensures (set o <- soup, ooo <- collectObjectOwnerAvoiding(o,pivot) :: ooo)  == collectOwnerAvoiding(soup,pivot)
///
///
// ONLY_PIVOT
///  ensures collectBeyondPivot(soup, pivot) == flattenOnlyPivot(soup, pivot) == flownerOnlyPivot(soup,pivot) == rv
///
// FLOWNER_SHORTCUT_OnlyBeyond
///   see ONLY_PIVOT?
///
// FLOWNER_ALL_ALL
///  whole bunch of FLOWER_ lemmas ingored
//
///
//
///
///
//
///
///
//
///
///
