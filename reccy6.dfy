include "Ownership-Recursive.dfy"


// predicate recInside(part : Object, whole : Object) : (r : bool)
//      requires part.Ready()
//     decreases part.AMFO
// {
//   || (part == whole)
//   || (exists x <- part.owner :: recInside(x,whole))
// }






lemma CLONING_PRESERVES_INSIDE(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)

  requires strictlyInside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
  {
    assert inside(k,l);
    InsideRecInside2(k,l);
    assert recInside(k,l);
    assert v == m.m[k];
    assert w == m.m[l];

    assert strictlyInside(l,m.o);
    assert inside(l,m.o);
    transitiveInside(k,l,m.o);
    assert inside(k,m.o);

    assert
      || (k == l)
      || (exists x <- k.owner :: recInside(x,l));

    if (k == l) {
            assert v == w;
            return;
        }

    assert (exists x <- k.owner :: recInside(x,l));
    var j :| (j in k.owner) && recInside(j,l);

    InsideRecInside1(j,l);
    assert inside(j,l);

    var u := m.m[j];

    assert klonLine(k,v,m);
    assert klonIdentity(k,v,m);
    assert strictlyInside(k,m.o);
    KLON_IDENTITY(k,v,m);
    assert v.owner == mapThruKlon(k.owner,m);
    assert u in v.owner;
    assert inside(v,u);

    assert recInside(j,l);
    InsideRecInside1(j,l);
    assert inside(j,l);

    assert inside(k,j);
    transitiveInside(k,j,l);
    assert inside(k,l);

    CLONING_PRESERVES_INSIDE(j,u,l,w,m);
    assert inside(u,w);
    transitiveInside(v,u,w);
    assert inside(v,w);
}






lemma CLONEQ(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)

  requires k == l
   ensures v == w

//  requires strictlyInside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
   {}




lemma CLONE_OUTSIDE1(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)



  requires outside(k,m.o)
  requires outside(l,m.o)
  requires inside(k,l)
   ensures inside(v,w)
   {}





lemma CLONE_PIVOUT2(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)

  requires k == m.o
   ensures v == m.c
  requires outside(l,m.o)
   ensures outside(w,m.c)
  requires inside(k,l)
   ensures inside(v,w)
   {
    assert inside(k,l);
    assert v == m.c;
    assert l == w;
    assert outside(l,m.o);
    assert outside(l,k);

    assert outside(w,m.c);
    assert outside(w,v);
assert v == m.m[k];
assert w == m.m[l];
    assert inside(v,w);
   }



lemma CLONE_INOUT35(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO
  requires k.Ready()
  requires v.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(k)
  requires v == m.m[k]
  requires klonLine(k,v,m)

  requires l.Ready()
  requires w.Ready()
  requires klonCalid(m)
  requires m.objectInKlon(l)
  requires w == m.m[l]
  requires klonLine(l,w,m)

  requires strictlyInside(k,m.o)
   ensures v == m.m[k]
   ensures strictlyInside(v,m.c)

  requires pivotlyOutside(l,m.o)
   ensures  w == m.m[l]
  requires inside(k,l)
   ensures inside(v,w)
   {
assert inside(k,l);
  assert strictlyInside(k,m.o);
   assert v == m.m[k];
   assert strictlyInside(v,m.c);


   assert inside(v,w);
   }